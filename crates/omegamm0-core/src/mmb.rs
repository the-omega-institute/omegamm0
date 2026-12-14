//! Independent interpreter for stripped MM0B v1 calculation certificates.
//! Only public definitions and single-hypothesis conversions are supported.
//! IDs always come from this statement's arena, never directly from the file.
use crate::{
    limits::{base, end},
    spec::{same, sort, Tokens},
    Error::*,
    Result,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const ARITY: usize = 8;
const TERMS: usize = 512;
const NODES: usize = 4096;
const VAR: usize = TERMS;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == ok, r.is_err() ==> r.unwrap_err() == Proof,
))]
fn check(ok: bool) -> Result<()> {
    if ok {
        Ok(())
    } else {
        Err(Proof)
    }
}

#[derive(Clone, Copy)]
struct Bytes<'a>(&'a [u8]);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Bytes<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == (len <= old(self).0.len()),
            r.is_ok() ==> r.unwrap()@ == old(self).0@.take(len as int),
            r.is_ok() ==> final(self).0@ == old(self).0@.skip(len as int),
            r.is_err() ==> r.unwrap_err() == Proof,
    ))]
    fn take(&mut self, len: usize) -> Result<&'a [u8]> {
        let split = end(0, len, self.0.len()).ok_or(Proof)?;
        let (head, rest) = self.0.split_at(split);
        self.0 = rest;
        Ok(head)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == (len <= old(self).0.len() && (len == 0 || len == 1 || len == 2 || len == 4)),
            r.is_ok() ==> final(self).0.len() + len == old(self).0.len(),
            r.is_ok() ==> r.unwrap() <= u32::MAX,
    ))]
    fn number(&mut self, len: usize) -> Result<usize> {
        Ok(crate::reader::little(self.take(len)?).ok_or(Proof)? as usize)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).0.len() < old(self).0.len() && r.unwrap().0 < 64,
            r.is_ok() ==> r.unwrap().0 == old(self).0@[0] % 64,
    ))]
    fn cmd(&mut self) -> Result<(u8, usize)> {
        let tag = self.take(1)?[0];
        let (op, width) = crate::reader::split(tag);
        let n = self.number(width)?;
        check(tag < 64 || n > 0)?;
        Ok((op, n))
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() == (self.0.len() < 8 && forall|i:int| 0 <= i < self.0.len() ==> self.0@[i] == 0),
    ))]
    fn finish(self) -> Result<()> {
        check(self.0.len() < 8)?;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= self.0.len(), forall|j:int| 0 <= j < i ==> self.0@[j] == 0,
            decreases self.0.len() - i,
        ))]
        while i < self.0.len() {
            check(self.0[i] == 0)?;
            i += 1;
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap() < 3 && final(self).0.len() + 8 == old(self).0.len(),
            r.is_ok() ==> r.unwrap() == old(self).0@[7],
    ))]
    fn ty(&mut self) -> Result<u8> {
        let bytes = self.take(8)?;
        check(same(bytes.split_at(7).0, &[0; 7]) && bytes[7] < 3)?;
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Table<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap().offset == offset + block.len(),
            r.is_ok() ==> r.unwrap().headers.0.len() == count * 8,
    ))]
    fn new(block: &'a [u8], offset: usize, count: usize) -> Result<Self> {
        let mut data = Bytes(block);
        let headers = Bytes(data.take(count.checked_mul(8).ok_or(Proof)?)?);
        Ok(Self {
            headers,
            data,
            offset: offset.checked_add(block.len()).ok_or(Proof)?,
        })
    }

    // Requiring contiguous entries prevents overlaps and offsets into proof data.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap().n <= ARITY && r.unwrap().sort < 3,
            r.is_ok() && theorem ==> r.unwrap().n == 0 && r.unwrap().sort == 0,
            r.is_ok() ==> final(self).headers.0.len() + 8 == old(self).headers.0.len(),
    ))]
    fn entry(&mut self, theorem: bool) -> Result<Signature<'a>> {
        let n = self.headers.number(2)?;
        if n > ARITY {
            return Err(ResourceLimit);
        }
        let flags = self.headers.number(2)?;
        check(self.headers.number(4)? == base(self.offset, self.data.0.len()).ok_or(Proof)?)?;
        let mut sig = Signature {
            n,
            sort: 0,
            ..Signature::default()
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= n <= ARITY, sig.n == n, sig.sort == 0,
                self.headers.0.len() + 8 == old(self).headers.0.len(),
            decreases n - i,
        ))]
        while i < n {
            sig.args[i] = self.data.ty()?;
            i += 1;
        }
        if theorem {
            check(n == 0 && flags == 0)?
        } else {
            sig.sort = self.data.ty()?;
            check(flags & !128 == sig.sort as usize)?;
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (self.headers.0.len() == 0 && self.data.0.len() == 0),
    ))]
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

use crate::stack::Stack;

// One-based links, newest declaration first. Zero ends a bucket.
const BUCKETS: usize = 4096;

struct Index<const N: usize> {
    heads: [u16; BUCKETS],
    prev: [u16; N],
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn bucket(s: Seq<u8>) -> int
        decreases s.len(),
    {
        if s.len() == 0 { 0 }
        else { (31 * bucket(s.drop_last()) + s.last() as int) % 4096 }
    }

    // The link points to the last matching bucket among the first n names.
    spec fn latest(names: Seq<&[u8]>, n: int, key: int, link: int) -> bool {
        &&& 0 <= link <= n <= names.len()
        &&& link > 0 ==> bucket(names[link - 1]@) == key
        &&& forall|i: int| link <= i < n ==> bucket(#[trigger] names[i]@) != key
    }

    spec fn indexed<const N: usize>(names: &Stack<&[u8], N>, seen: &Index<N>) -> bool {
        &&& names.len <= N
        &&& forall|k: int| 0 <= k < BUCKETS ==>
            latest(names.slots@, names.len as int, k, #[trigger] seen.heads@[k] as int)
        &&& forall|i: int| 0 <= i < names.len ==>
            latest(names.slots@, i, bucket(names.slots@[i]@), #[trigger] seen.prev@[i] as int)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r < BUCKETS, r == bucket(name@),
))]
fn name_bucket(name: &[u8]) -> usize {
    let mut i = 0;
    let mut h = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(), h < BUCKETS, h == bucket(name@.take(i as int)),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let next = name@.take(i + 1);
            assert(next.drop_last() == name@.take(i as int));
            assert(next.last() == name@[i as int]);
        }
        h = (31 * h + usize::from(name[i])) % BUCKETS;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(name@.take(i as int) == name@); }
    h
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires indexed(old(names), old(seen)),
    ensures r.is_ok() ==> indexed(final(names), final(seen)),
        r.is_ok() ==> final(names).len == old(names).len + 1,
        r.is_ok() ==> forall|i: int| 0 <= i < old(names).len ==>
            (#[trigger] old(names).slots@[i])@ != name@,
))]
fn register<'a, const N: usize>(
    names: &mut Stack<&'a [u8], N>,
    seen: &mut Index<N>,
    name: &'a [u8],
) -> Result<()> {
    let slot = name_bucket(name);
    let head = seen.heads[slot];
    let mut link = head as usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexed(names, seen), bucket(name@) == slot,
            link <= names.len, link > 0 ==> bucket(names.slots@[link - 1]@) == slot,
            forall|j: int| link <= j < names.len ==> (#[trigger] names.slots@[j])@ != name@,
        decreases link,
    ))]
    while link != 0 {
        let i = link - 1;
        if same(names.slots[i], name) {
            return Err(Syntax);
        }
        link = seen.prev[i] as usize;
    }
    let index = names.len;
    if index >= u16::MAX as usize {
        return Err(ResourceLimit);
    }
    names.push(name)?;
    seen.prev[index] = head;
    seen.heads[slot] = names.len as u16;
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<const N: usize> Stack<Item, N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).len + 1 == old(self).len,
            r.is_ok() ==> old(self).slots@[final(self).len as int] == Item::Expr(r.unwrap()),
    ))]
    fn expr(&mut self) -> Result<Id> {
        match self.pop()? {
            Item::Expr(e) => Ok(e),
            _ => Err(Proof),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).len + 1 == old(self).len,
            r.is_ok() ==> old(self).slots@[final(self).len as int] == Item::Goal(r.unwrap().0, r.unwrap().1),
    ))]
    fn goal(&mut self) -> Result<(Id, Id)> {
        match self.pop()? {
            Item::Goal(a, b) => Ok((a, b)),
            _ => Err(Proof),
        }
    }
}

// Terms are append-only. The saved length also indexes the newly appended
// signature for a definition. Entries live for one attempt only.
#[derive(Clone, Copy)]
struct Checked<'a> {
    terms: usize,
    plan: &'a [u8],
    body: &'a [u8],
    text: &'a [u8],
    cost: usize,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Checked<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> self.plan@ == plan@ && self.body@ == body@,
            r ==> self.text.len() <= text.len() && text@.take(self.text.len() as int) == self.text@,
    ))]
    fn same_bytes(&self, plan: &[u8], body: &[u8], text: &[u8]) -> bool {
        same(self.plan, plan)
            && same(self.body, body)
            && self.text.len() <= text.len()
            && same(self.text, text.split_at(self.text.len()).0)
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> self.terms == terms && self.plan@ == plan@ && self.body@ == body@,
            r ==> self.text.len() <= text.len() && text@.take(self.text.len() as int) == self.text@,
    ))]
    fn matches(&self, terms: usize, plan: &[u8], body: &[u8], text: &[u8]) -> bool {
        self.terms == terms && self.same_bytes(plan, body, text)
    }
}

// All referenced term indices remain fixed as definitions are appended.
// A new declaration can still shadow an argument of the earlier definition.
#[derive(Clone, Copy)]
struct Definition<'a> {
    checked: Checked<'a>,
    vars: [&'a [u8]; ARITY],
    names: usize,
}

struct Machine<'a, const N: usize, const T: usize> {
    terms: Stack<Signature<'a>, T>,
    nodes: Stack<Node, N>,
    heap: Stack<Item, N>,
    stack: Stack<Item, N>,
    todo: Stack<Id, N>,
    saved: Stack<Id, N>,
    budget: usize,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, const N: usize, const T: usize> Machine<'a, N, T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.nodes.len == 0 && r.stack.len == 0 && r.terms.len == 0 && r.heap.len == 0,
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap() == old(self).nodes.len && final(self).nodes.len <= N,
            r.is_ok() ==> final(self).nodes.slots@[r.unwrap() as int] == node,
    ))]
    fn alloc(&mut self, node: Node) -> Result<Id> {
        check(N <= NODES)?;
        let id = self.nodes.len;
        self.nodes.push(node)?;
        Ok(id as Id)
    }

    // A unifier is checked against the declared body before any use by Unfold.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).budget < old(self).budget && final(self).todo.len == 0,
            final(self).nodes == old(self).nodes,
            final(self).stack == old(self).stack,
    ))]
    fn unify(&mut self, plan: &[u8], args: &[Id], goal: Id, mut hyp: Option<Id>) -> Result<()> {
        let mut code = Bytes(plan);
        self.saved.len = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= args.len(), self.budget == old(self).budget, self.nodes == old(self).nodes, self.stack == old(self).stack, decreases args.len() - i))]
        while i < args.len() {
            self.saved.push(args[i])?;
            i += 1;
        }
        self.todo.push(goal)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.budget <= old(self).budget, self.nodes == old(self).nodes, self.stack == old(self).stack,
            decreases self.budget,
        ))]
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
                    let mut j = sig.n;
                    check(j <= ARITY)?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant j <= ARITY, self.budget < old(self).budget, self.nodes == old(self).nodes, self.stack == old(self).stack,
                        decreases j,
                    ))]
                    while j > 0 {
                        j -= 1;
                        self.todo.push(node.children[j])?;
                    }
                }
                _ => return Err(Proof),
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> theorem == r.unwrap().1.is_some(),
            r.is_ok() ==> final(self).stack.len == 0 && r.unwrap().0 < final(self).nodes.len,
    ))]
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
        let mut i = 0;
        check(sig.n <= ARITY)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sig.n <= ARITY, decreases sig.n - i))]
        while i < sig.n {
            vars[i] = self.alloc(Node {
                head: (VAR + i) as u16,
                sort: sig.args[i],
                ..Node::default()
            })?;
            self.heap.push(Expr(vars[i]))?;
            i += 1;
        }
        let mut code = Bytes(body);
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases code.0.len()))]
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
                    let mut j = t.n;
                    check(j <= ARITY)?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= ARITY, decreases j))]
                    while j > 0 {
                        j -= 1;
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
                    let mut j = self.terms.get(x.head as usize)?.n;
                    check(j <= ARITY)?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= ARITY, decreases j))]
                    while j > 0 {
                        j -= 1;
                        self.stack.push(Goal(x.children[j], y.children[j]))?;
                    }
                }
                (0x1b, 0) => {
                    let new = self.stack.expr()?;
                    let (a, b) = self.stack.goal()?;
                    let x = self.nodes.get(a as usize)?;
                    let def = self.terms.get(x.head as usize)?;
                    check(!def.plan.is_empty())?;
                    check(def.n <= ARITY)?;
                    self.unify(def.plan, x.children.split_at(def.n).0, new, None)?;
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
        self.unify(sig.plan, vars.split_at(sig.n).0, goal, hyp)?;
        Ok((goal, hyp))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(t).0.len() <= old(t).0.len(),
        decreases if depth <= 160 { 161 - depth } else { 0int },
    ))]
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
        // Generated formulas have one space between tokens. Require both
        // boundaries so a longer identifier can never match by prefix.
        let arity = sig.n;
        let group = depth != 0 && arity != 0;
        let bytes = t.0;
        let name = sig.name;
        let start = if group { 3 } else { 1 };
        let prefix_ok = if group {
            bytes.starts_with(b" ( ")
        } else {
            bytes.first() == Some(&b' ')
        };
        if prefix_ok
            && name.len() < bytes.len() - start
            && bytes[start + name.len()] == b' '
            && &bytes[start..start + name.len()] == name
        {
            t.0 = &bytes[start + name.len()..];
        } else {
            if group {
                t.need(b"(")?;
            }
            t.need(name)?;
        }
        if arity == 0 {
            return Ok(());
        }
        let mut i = 0;
        check(sig.n <= ARITY)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sig.n <= ARITY, depth <= 160, t.0.len() <= old(t).0.len(), decreases sig.n - i))]
        while i < sig.n {
            self.formula(t, vars, node.children[i], depth + 1)?;
            i += 1;
        }
        if group {
            if t.0.starts_with(b" )") {
                t.0 = &t.0[2..];
            } else {
                t.need(b")")?;
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires indexed(old(names), old(seen)),
        ensures r.is_ok() ==> indexed(final(names), final(seen)),
            r.is_ok() ==> final(names).len == old(names).len + 1,
            r.is_ok() ==> final(t).0.len() < old(t).0.len(),
    ))]
    fn declaration(
        &mut self,
        t: &mut Tokens<'a>,
        mut sig: Signature<'a>,
        body: &'a [u8],
        theorem: bool,
        names: &mut Stack<&'a [u8], N>,
        seen: &mut Index<N>,
        recent: &mut Option<Checked<'a>>,
        definition: &mut Option<Definition<'a>>,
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
        register(names, seen, sig.name)?;
        let tail = t.0;
        if !theorem && !primitive {
            if let Some(last) = definition {
                let prev = &last.checked;
                let old_sig = self.terms.get(prev.terms)?;
                if sig.n == old_sig.n
                    && sig.args == old_sig.args
                    && sig.sort == old_sig.sort
                    && prev.same_bytes(sig.plan, body, tail)
                {
                    check(sig.n <= ARITY && last.names <= names.len)?;
                    let mut k = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant k <= sig.n <= ARITY, last.names <= names.len <= N,
                        decreases sig.n - k,
                    ))]
                    while k < sig.n {
                        if names.slots[last.names..names.len].contains(&last.vars[k]) {
                            return Err(Syntax);
                        }
                        k += 1;
                    }
                    self.budget = self.budget.checked_sub(prev.cost).ok_or(ResourceLimit)?;
                    t.0 = tail.split_at(prev.text.len()).1;
                    last.names = names.len;
                    return self.terms.push(sig);
                }
            }
        }
        let mut vars: [&[u8]; ARITY] = [&[]; ARITY];
        let mut n = 0;
        check(sig.n <= ARITY)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant n <= sig.n <= ARITY, t.0.len() <= tail.len() < old(t).0.len(), names.len <= N,
            decreases sig.n - n,
        ))]
        loop {
            if !t.take(b"(")? {
                break;
            }
            let start = n;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant start <= n <= sig.n <= ARITY, t.0.len() <= tail.len() < old(t).0.len(), names.len <= N,
                decreases t.0.len(),
            ))]
            loop {
                if t.take(b":")? {
                    break;
                }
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
            check(start < n)?;
            let mut k = start;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= n <= ARITY, decreases n - k))]
            while k < n {
                check(sig.args[k] == ty)?;
                k += 1;
            }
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
        let text = t.0;
        let budget = self.budget;
        if theorem {
            if let Some(previous) = *recent {
                if previous.matches(self.terms.len, sig.plan, body, text) {
                    self.budget = budget.checked_sub(previous.cost).ok_or(ResourceLimit)?;
                    t.0 = text.split_at(previous.text.len()).1;
                    return Ok(());
                }
            }
        }
        if primitive {
            check(body.is_empty())?
        } else {
            let (goal, hyp) = self.execute(sig, body, theorem)?;
            if let Some(h) = hyp {
                t.need(b"$")?;
                self.formula(t, vars.split_at(n).0, h, 0)?;
                t.need(b"$")?;
                t.need(b">")?;
            }
            t.need(b"$")?;
            self.formula(t, vars.split_at(n).0, goal, 0)?;
            t.need(b"$")?;
        }
        t.need(b";")?;
        if theorem {
            // Include the terminating semicolon so a match cannot consume
            // only a prefix of the next declaration's final token.
            *recent = Some(Checked {
                terms: self.terms.len,
                plan: sig.plan,
                body,
                text: text.split_at(text.len() - t.0.len()).0,
                cost: budget.checked_sub(self.budget).ok_or(Proof)?,
            });
        } else {
            if !primitive {
                *definition = Some(Definition {
                    checked: Checked {
                        terms: self.terms.len,
                        plan: sig.plan,
                        body,
                        text: tail.split_at(tail.len() - t.0.len()).0,
                        cost: budget.checked_sub(self.budget).ok_or(Proof)?,
                    },
                    vars,
                    names: names.len,
                });
            }
            self.terms.push(sig)?;
        }
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> proof.len() >= 48 && proof@.take(8) == b"MM0B\x01\x03\0\0"@,
))]
pub fn verify(target: &[u8], proof: &[u8]) -> Result<()> {
    if proof.len() <= 32768 {
        // Size only selects the initial workspace. Even a tiny file may
        // contain more than 32 terms. Retry once from the original bytes.
        let result = if proof.len() <= 2048 {
            verify_sized::<64, 32>(target, proof)
        } else {
            verify_sized::<512, 64>(target, proof)
        };
        if result != Err(ResourceLimit) {
            return result;
        }
    }
    verify_sized::<NODES, TERMS>(target, proof)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> proof.len() >= 48 && proof@.take(8) == b"MM0B\x01\x03\0\0"@,
))]
fn verify_sized<const N: usize, const T: usize>(target: &[u8], proof: &[u8]) -> Result<()> {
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
    let mut seen = Index { heads: [0; BUCKETS], prev: [0; N] };
    let mut recent = [None; 64];
    let mut definitions = [None; 4];
    let mut vm = Machine::<N, T>::new(proof.len());
    t.need(b"provable")?;
    let mut expected: u8 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant expected <= 3, decreases 3 - expected))]
    while expected < 3 {
        check(code.cmd()? == (4, 2))?;
        t.need(b"sort")?;
        check(sort(&mut t)? == expected)?;
        expected += 1;
        t.need(b";")?;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant indexed(&names, &seen),
        decreases code.0.len(),
    ))]
    loop {
        let before = code.0.len();
        let (op, size) = code.cmd()?;
        if op == 0 && size == 0 {
            break;
        }
        let body = code.take(base(size, before - code.0.len()).ok_or(Proof)?)?;
        let theorem = crate::reader::declaration(op).ok_or(Proof)?;
        let sig = if theorem {
            thms.entry(true)?
        } else {
            terms.entry(false)?
        };
        // The index only selects a candidate. A hit requires exact byte comparisons.
        let mut slot = body.len();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= sig.plan.len(), code.0.len() < before,
            decreases sig.plan.len() - j,
        ))]
        while j < sig.plan.len() && j < 16 {
            slot = slot.wrapping_mul(31).wrapping_add(sig.plan[j] as usize);
            j += 1;
        }
        vm.declaration(
            &mut t,
            sig,
            body,
            theorem,
            &mut names,
            &mut seen,
            &mut recent[slot % 64],
            &mut definitions[slot % 4],
        )?;
    }
    check(code.0 == [0; 4] && terms.done() && thms.done() && t.next()?.is_empty())
}
