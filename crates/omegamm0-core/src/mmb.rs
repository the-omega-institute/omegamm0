//! Independent interpreter for stripped MM0B v1 calculation certificates.
//! Only public definitions and single-hypothesis conversions are supported.
//! IDs always come from this statement's arena, never directly from the file.
use crate::{
    limits::{base, end},
    spec::{sort, Tokens},
    Error::*,
    Result,
};

const ARITY: usize = 8;
const TERMS: usize = 512;
const NODES: usize = 4096;
const VAR: usize = TERMS;

fn check(ok: bool) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Proof)
    }
}

#[derive(Clone, Copy)]
struct Bytes<'a>(&'a [u8]);
impl<'a> Bytes<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8]> {
        let split = end(0, len, self.0.len()).ok_or(Proof)?;
        let (head, rest) = self.0.split_at(split);
        self.0 = rest;
        Ok(head)
    }
    fn number(&mut self, len: usize) -> Result<usize> {
        let mut data = [0; 4];
        data.get_mut(..len)
            .ok_or(Proof)?
            .copy_from_slice(self.take(len)?);
        Ok(u32::from_le_bytes(data) as usize)
    }
    fn cmd(&mut self) -> Result<(u8, usize)> {
        let tag = self.take(1)?[0];
        let op = tag & 63;
        let n = self.number([0, 1, 2, 4][(tag >> 6) as usize])?;
        check(tag < 64 || n > 0)?;
        Ok((op, n))
    }
    fn finish(self) -> Result<()> {
        check(self.0.len() < 8 && self.0.iter().all(|&b| b == 0))
    }
    fn ty(&mut self) -> Result<u8> {
        let bytes = self.take(8)?;
        check(bytes[..7] == [0; 7] && bytes[7] < 3)?;
        Ok(bytes[7])
    }
}

#[derive(Clone, Copy, Default)]
struct Signature<'a> {
    name: &'a [u8],
    args: [u8; ARITY],
    n: usize,
    sort: u8,
    plan: &'a [u8],
}

struct Table<'a> {
    headers: Bytes<'a>,
    data: Bytes<'a>,
    offset: usize,
}

impl<'a> Table<'a> {
    fn new(block: &'a [u8], offset: usize, count: usize) -> Result<Self> {
        let mut data = Bytes(block);
        let headers = Bytes(data.take(count.checked_mul(8).ok_or(Proof)?)?);
        Ok(Self {
            headers,
            data,
            offset: offset + block.len(),
        })
    }

    // Requiring contiguous entries prevents overlaps and offsets into proof data.
    fn entry(&mut self, theorem: bool) -> Result<Signature<'a>> {
        let n = self.headers.number(2)?;
        if n > ARITY {
            return Err(ResourceLimit);
        }
        let flags = self.headers.number(2)?;
        check(self.headers.number(4)? == self.offset - self.data.0.len())?;
        let mut sig = Signature {
            n,
            ..Signature::default()
        };
        for a in &mut sig.args[..n] {
            *a = self.data.ty()?;
        }
        if theorem {
            check(n == 0 && flags == 0)?
        } else {
            sig.sort = self.data.ty()?;
            check(flags & !128 == usize::from(sig.sort))?;
        }
        if theorem || flags & 128 != 0 {
            // The next entry starts at an aligned address. Reject nonzero padding.
            let next = if self.headers.0.is_empty() {
                self.offset
            } else {
                let mut ahead = self.headers;
                ahead.take(4)?;
                ahead.number(4)?
            };
            check(next == self.offset || (next % 8 == 0 && next < self.offset))?;
            let len = base(self.data.0.len(), self.offset - next).ok_or(Proof)?;
            check(len > 0)?;
            sig.plan = self.data.take(len)?;
        }
        Ok(sig)
    }
    fn done(&self) -> bool {
        self.headers.0.is_empty() && self.data.0.is_empty()
    }
}

type Id = u16;
#[derive(Clone, Copy, Default)]
struct Node {
    head: u16,
    sort: u8,
    children: [Id; ARITY],
}

#[derive(Clone, Copy, Default)]
enum Item {
    #[default]
    Empty,
    Expr(Id),
    Proven(Id),
    Goal(Id, Id),
    Equal(Id, Id),
}

struct Stack<T, const N: usize> {
    slots: [T; N],
    len: usize,
}
impl<T: Copy + Default, const N: usize> Stack<T, N> {
    fn new() -> Self {
        Self {
            slots: [T::default(); N],
            len: 0,
        }
    }
    fn push(&mut self, item: T) -> Result<()> {
        *self.slots.get_mut(self.len).ok_or(ResourceLimit)? = item;
        self.len += 1;
        Ok(())
    }
    fn pop(&mut self) -> Result<T> {
        self.len = base(self.len, 1).ok_or(Proof)?;
        Ok(self.slots[self.len])
    }
    fn get(&self, i: usize) -> Result<T> {
        self.slots[..self.len].get(i).copied().ok_or(Proof)
    }
}
impl Stack<Item, NODES> {
    fn expr(&mut self) -> Result<Id> {
        match self.pop()? {
            Item::Expr(e) => Ok(e),
            _ => Err(Proof),
        }
    }
    fn goal(&mut self) -> Result<(Id, Id)> {
        match self.pop()? {
            Item::Goal(a, b) => Ok((a, b)),
            _ => Err(Proof),
        }
    }
}

struct Machine<'a> {
    terms: Stack<Signature<'a>, TERMS>,
    nodes: Stack<Node, NODES>,
    heap: Stack<Item, NODES>,
    stack: Stack<Item, NODES>,
    todo: Stack<Id, NODES>,
    saved: Stack<Id, NODES>,
    budget: usize,
}
impl<'a> Machine<'a> {
    fn new(bytes: usize) -> Self {
        Self {
            terms: Stack::new(),
            nodes: Stack::new(),
            heap: Stack::new(),
            stack: Stack::new(),
            todo: Stack::new(),
            saved: Stack::new(),
            budget: bytes.saturating_mul(64),
        }
    }
    fn alloc(&mut self, node: Node) -> Result<Id> {
        let id = self.nodes.len;
        self.nodes.push(node)?;
        Ok(id as Id)
    }

    // A unifier is checked against the declared body before any use by Unfold.
    fn unify(&mut self, plan: &[u8], args: &[Id], goal: Id, mut hyp: Option<Id>) -> Result<()> {
        let mut code = Bytes(plan);
        self.saved.len = 0;
        for &arg in args {
            self.saved.push(arg)?;
        }
        self.todo.push(goal)?;
        loop {
            self.budget = self.budget.checked_sub(1).ok_or(ResourceLimit)?;
            match code.cmd()? {
                (0, 0) => {
                    check(self.todo.len == 0 && hyp.is_none())?;
                    return code.finish();
                }
                (0x32, i) => check(self.todo.pop()? == self.saved.get(i)?)?,
                (0x36, 0) => {
                    check(self.todo.len == 0)?;
                    self.todo.push(hyp.take().ok_or(Proof)?)?;
                }
                (op @ (0x30 | 0x31), i) => {
                    let id = self.todo.pop()?;
                    let node = self.nodes.get(id as usize)?;
                    let sig = self.terms.get(i)?;
                    check(node.head as usize == i)?;
                    if op == 0x31 {
                        self.saved.push(id)?;
                    }
                    for &child in node.children[..sig.n].iter().rev() {
                        self.todo.push(child)?;
                    }
                }
                _ => return Err(Proof),
            }
        }
    }

    fn execute(
        &mut self,
        sig: Signature<'a>,
        body: &[u8],
        theorem: bool,
    ) -> Result<(Id, Option<Id>)> {
        use Item::*;
        self.nodes.len = 0;
        self.heap.len = 0;
        let mut hyp = None;
        let mut vars = [0; ARITY];
        for (i, slot) in vars.iter_mut().enumerate().take(sig.n) {
            *slot = self.alloc(Node {
                head: (VAR + i) as u16,
                sort: sig.args[i],
                ..Node::default()
            })?;
            self.heap.push(Expr(*slot))?;
        }
        let mut code = Bytes(body);
        loop {
            match code.cmd()? {
                (0, 0) => break,
                (op @ (0x10 | 0x11), i) => {
                    let t = self.terms.get(i)?;
                    let mut node = Node {
                        head: i as u16,
                        sort: t.sort,
                        ..Node::default()
                    };
                    for j in (0..t.n).rev() {
                        let child = self.stack.expr()?;
                        check(self.nodes.get(child as usize)?.sort == t.args[j])?;
                        node.children[j] = child;
                    }
                    let e = Expr(self.alloc(node)?);
                    self.stack.push(e)?;
                    if op == 0x11 {
                        self.heap.push(e)?;
                    }
                }
                (0x12, i) => match self.heap.get(i)? {
                    Equal(a, b) => check(self.stack.goal()? == (a, b))?,
                    e => self.stack.push(e)?,
                },
                (0x16, 0) if theorem && hyp.is_none() => {
                    let e = self.stack.expr()?;
                    check(self.nodes.get(e as usize)?.sort == 0)?;
                    hyp = Some(e);
                    self.heap.push(Proven(e))?;
                }
                (0x17, 0) => {
                    let Proven(b) = self.stack.pop()? else {
                        return Err(Proof);
                    };
                    let a = self.stack.expr()?;
                    self.stack.push(Proven(a))?;
                    self.stack.push(Goal(a, b))?;
                }
                (0x18, 0) => {
                    let (a, b) = self.stack.goal()?;
                    check(a == b)?;
                }
                (0x19, 0) => {
                    let (a, b) = self.stack.goal()?;
                    self.stack.push(Goal(b, a))?;
                }
                (0x1a, 0) => {
                    let (a, b) = self.stack.goal()?;
                    let x = self.nodes.get(a as usize)?;
                    let y = self.nodes.get(b as usize)?;
                    check(x.head == y.head)?;
                    for j in (0..self.terms.get(x.head as usize)?.n).rev() {
                        self.stack.push(Goal(x.children[j], y.children[j]))?;
                    }
                }
                (0x1b, 0) => {
                    let new = self.stack.expr()?;
                    let (a, b) = self.stack.goal()?;
                    let x = self.nodes.get(a as usize)?;
                    let def = self.terms.get(x.head as usize)?;
                    check(!def.plan.is_empty())?;
                    self.unify(def.plan, &x.children[..def.n], new, None)?;
                    self.stack.push(Goal(new, b))?;
                }
                (0x1c, 0) => {
                    let (a, b) = self.stack.goal()?;
                    self.stack.push(Equal(a, b))?;
                    self.stack.push(Goal(a, b))?;
                }
                (0x1e, 0) => {
                    let eq @ Equal(..) = self.stack.pop()? else {
                        return Err(Proof);
                    };
                    self.heap.push(eq)?;
                }
                (0x1f, 0) => {
                    let item = self.stack.pop()?;
                    check(!matches!(item, Goal(..)))?;
                    self.stack.push(item)?;
                    self.heap.push(item)?;
                }
                _ => return Err(Proof),
            }
        }
        check(code.0.is_empty() && self.stack.len == 1 && theorem == hyp.is_some())?;
        let goal = match (theorem, self.stack.pop()?) {
            (true, Proven(id)) | (false, Expr(id)) => id,
            _ => return Err(Proof),
        };
        check(self.nodes.get(goal as usize)?.sort == sig.sort)?;
        self.unify(sig.plan, &vars[..sig.n], goal, hyp)?;
        Ok((goal, hyp))
    }

    fn formula(&self, t: &mut Tokens<'_>, vars: &[&[u8]], id: Id, depth: usize) -> Result<()> {
        if depth > 160 {
            return Err(ResourceLimit);
        }
        let node = self.nodes.get(id as usize)?;
        let head = node.head as usize;
        if head >= VAR {
            return t.need(vars.get(head - VAR).ok_or(Proof)?);
        }
        let sig = self.terms.get(head)?;
        let group = depth != 0 && sig.n != 0;
        if group {
            t.need(b"(")?;
        }
        t.need(sig.name)?;
        for &child in &node.children[..sig.n] {
            self.formula(t, vars, child, depth + 1)?;
        }
        if group {
            t.need(b")")?;
        }
        Ok(())
    }

    fn declaration(
        &mut self,
        t: &mut Tokens<'a>,
        mut sig: Signature<'a>,
        body: &[u8],
        theorem: bool,
        names: &mut Stack<&'a [u8], 4096>,
    ) -> Result<()> {
        let primitive = !theorem && sig.plan.is_empty();
        t.need(if theorem {
            b"theorem"
        } else if primitive {
            b"term"
        } else {
            b"def"
        })?;
        sig.name = t.name()?;
        if names.slots[..names.len].contains(&sig.name) {
            return Err(Syntax);
        }
        names.push(sig.name)?;
        let mut vars: [&[u8]; ARITY] = [&[]; ARITY];
        let mut n = 0;
        while t.take(b"(")? {
            let start = n;
            while !t.take(b":")? {
                let name = t.name()?;
                if n >= sig.n
                    || vars[..n].contains(&name)
                    || names.slots[..names.len].contains(&name)
                {
                    return Err(Syntax);
                }
                vars[n] = name;
                n += 1;
            }
            let ty = sort(t)?;
            check(start < n && sig.args[start..n].iter().all(|&a| a == ty))?;
            t.need(b")")?;
        }
        check(n == sig.n)?;
        t.need(b":")?;
        if !theorem {
            check(sig.sort == sort(t)?)?;
            if !primitive {
                t.need(b"=")?;
            }
        }
        if primitive {
            check(body.is_empty())?
        } else {
            let (goal, hyp) = self.execute(sig, body, theorem)?;
            if let Some(h) = hyp {
                t.need(b"$")?;
                self.formula(t, &vars[..n], h, 0)?;
                t.need(b"$")?;
                t.need(b">")?;
            }
            t.need(b"$")?;
            self.formula(t, &vars[..n], goal, 0)?;
            t.need(b"$")?;
        }
        t.need(b";")?;
        if !theorem {
            self.terms.push(sig)?;
        }
        Ok(())
    }
}

pub fn verify(target: &[u8], proof: &[u8]) -> Result<()> {
    let mut h = Bytes(proof);
    check(h.take(8)? == b"MM0B\x01\x03\0\0")?;
    let nt = h.number(4)?;
    let nh = h.number(4)?;
    check(h.number(4)? == 48)?;
    let th = h.number(4)?;
    let start = h.number(4)?;
    check(h.take(20)? == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0])?;
    let mut terms = Table::new(proof.get(48..th).ok_or(Proof)?, 48, nt)?;
    let mut thms = Table::new(proof.get(th..start).ok_or(Proof)?, th, nh)?;
    let mut code = Bytes(proof.get(start..).ok_or(Proof)?);
    let mut t = Tokens(target);
    let mut names = Stack::new();
    let mut vm = Machine::new(proof.len());
    t.need(b"provable")?;
    for expected in 0..3 {
        check(code.cmd()? == (4, 2))?;
        t.need(b"sort")?;
        check(sort(&mut t)? == expected)?;
        t.need(b";")?;
    }
    loop {
        let before = code.0.len();
        let (op, size) = code.cmd()?;
        if op == 0 && size == 0 {
            break;
        }
        let body = code.take(base(size, before - code.0.len()).ok_or(Proof)?)?;
        let sig = match op {
            5 => terms.entry(false)?,
            6 => thms.entry(true)?,
            // No axiom, local declaration, or unrecognized opcode.
            _ => return Err(Proof),
        };
        vm.declaration(&mut t, sig, body, op == 6, &mut names)?;
    }
    check(code.0 == [0; 4] && terms.done() && thms.done() && t.next()?.is_empty())
}
