//! OC01 NAND circuits and positive-hint LRAT. No CNF comes from the producer.
use crate::{
    Error::{Proof, ResourceLimit, Witness},
    Result,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const WIRES: usize = 65536;
const STEPS: usize = 16384;
const LIMIT: usize = 16 * 1024 * 1024;

struct Circuit<'a> {
    bytes: &'a [u8],
    inputs: usize,
    gates: usize,
    filter: usize,
    bad: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap() < WIRES,
    r.is_ok() ==> i + 2 <= b.len() && r.unwrap() == b[i as int] + 256 * b[i as int + 1],
))]
fn word(b: &[u8], i: usize) -> Result<usize> {
    if i >= b.len() || b.len() - i < 2 {
        return Err(Proof);
    }
    Ok(b[i] as usize + 256 * b[i + 1] as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == !(a && b),
))]
fn nand(a: bool, b: bool) -> bool {
    !(a && b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Circuit<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> ({
            let c = r.unwrap();
            &&& 0 < c.inputs
            &&& 2 + c.inputs + c.gates < WIRES
            &&& 0 < c.filter <= 2 + c.inputs + c.gates
            &&& 0 < c.bad <= 2 + c.inputs + c.gates
            &&& data.len() == 12 + 4*c.gates
            &&& c.bytes == data
        }),
    ))]
    fn parse(data: &'a [u8]) -> Result<Self> {
        if data.len() < 12 || data.split_at(4).0 != b"OC01" {
            return Err(Proof);
        }
        let inputs = word(data, 4)?;
        let gates = word(data, 6)?;
        let filter = word(data, 8)?;
        let bad = word(data, 10)?;
        let last = 2 + inputs + gates;
        if last >= WIRES {
            return Err(ResourceLimit);
        }
        if inputs == 0
            || data.len() != 12 + 4 * gates
            || filter == 0
            || filter > last
            || bad == 0
            || bad > last
        {
            return Err(Proof);
        }
        Ok(Self {
            bytes: data,
            inputs,
            gates,
            filter,
            bad,
        })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> ({
            let (a,b,z) = r.unwrap();
            &&& 0 < a < z < WIRES
            &&& 0 < b < z
            &&& z == self.inputs + i + 3
        }),
    ))]
    fn gate(&self, i: usize) -> Result<(usize, usize, usize)> {
        if i >= self.gates || i >= WIRES || self.inputs >= WIRES {
            return Err(Proof);
        }
        let a = word(self.bytes, 12 + 4 * i)?;
        let b = word(self.bytes, 14 + 4 * i)?;
        let z = 3 + self.inputs + i;
        if z >= WIRES || a == 0 || a >= z || b == 0 || b >= z {
            return Err(Proof);
        }
        Ok((a, b, z))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> w.len() * 8 >= self.inputs && w.len()*8 < self.inputs + 8,
    ))]
    fn witness(&self, w: &[u8]) -> Result<()> {
        if self.inputs >= WIRES - 2 || self.filter >= WIRES || self.bad >= WIRES {
            return Err(Proof);
        }
        if w.len() != (self.inputs + 7) / 8 {
            return Err(Witness);
        }
        let mut values = [false; WIRES];
        values[2] = true;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= w.len()*8, w.len() == (self.inputs + 7)/8, self.inputs < WIRES-2,
            decreases w.len()*8-i,
        ))]
        while i < w.len() * 8 {
            let bit = (w[i / 8] >> (i % 8)) & 1 == 1;
            if i < self.inputs {
                values[i + 3] = bit;
            } else if bit {
                return Err(Witness);
            }
            i += 1;
        }
        let mut g = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant g<=self.gates,
            decreases self.gates-g,
        ))]
        while g < self.gates {
            let (a, b, z) = self.gate(g)?;
            let out = nand(values[a], values[b]);
            values[z] = out;
            g += 1;
        }
        if values[self.filter] && !values[self.bad] {
            Ok(())
        } else {
            Err(Witness)
        }
    }

    // Clauses are terminated by zero padding. A tied input is a NOT gate.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> id > 0 && id <= 4 + 3*self.gates,
    ))]
    fn clause(&self, id: usize) -> Result<[i32; 3]> {
        if self.gates >= WIRES || id == 0 || id > 4 + 3 * self.gates {
            return Err(Proof);
        }
        if id == 1 {
            return Ok([-1, 0, 0]);
        }
        if id == 2 {
            return Ok([2, 0, 0]);
        }
        if id > 2 + 3 * self.gates {
            let wire = if id == 3 + 3 * self.gates {
                self.filter
            } else {
                self.bad
            };
            if wire == 0 || wire >= WIRES {
                return Err(Proof);
            }
            return Ok([wire as i32, 0, 0]);
        }
        let (a, b, z) = self.gate((id - 3) / 3)?;
        let (a, b, z) = (a as i32, b as i32, z as i32);
        Ok(match (id - 3) % 3 {
            0 => [a, z, 0],
            1 => [b, z, 0],
            _ if a == b => [-a, -z, 0],
            _ => [-a, -b, -z],
        })
    }
}

// Each integer consumes its own separator. Only the final zero uses LF.
struct Tokens<'a> {
    data: &'a [u8],
    pos: usize,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tokens<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> old(self).pos < final(self).pos <= old(self).data.len(),
            final(self).data == old(self).data,
            r.is_ok() ==> -1000000 < r.unwrap() < 1000000,
    ))]
    fn next(&mut self, hint: bool) -> Result<i32> {
        let b = self.data;
        let mut j = self.pos;
        if j >= b.len() {
            return Err(Proof);
        }
        let negative = b[j] == b'-';
        if negative {
            j += 1;
        }
        let start = j;
        let mut n = 0i32;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant old(self).pos <= start <= j <= b.len(), 0 <= n < 1000000,
            decreases b.len()-j,
        ))]
        while j < b.len() {
            let c = b[j];
            if c < b'0' || c > b'9' {
                break;
            }
            if n >= 100000 || (n == 0 && j > start) {
                return Err(Proof);
            }
            n = 10 * n + (c - b'0') as i32;
            j += 1;
        }
        let sep = if hint && n == 0 { b'\n' } else { b' ' };
        if start == j || j == b.len() || b[j] != sep || (negative && n == 0) {
            return Err(Proof);
        }
        self.pos = j + 1;
        Ok(if negative { -n } else { n })
    }
}

const WIDTH: usize = 128;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Tokens<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap() <= WIDTH && old(self).pos < final(self).pos <= old(self).data.len(),
            final(self).data == old(self).data,
    ))]
    fn literals(&mut self, out: &mut [i32; WIDTH]) -> Result<usize> {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant n<=WIDTH, self.pos>=old(self).pos, self.data==old(self).data,
            decreases WIDTH-n,
        ))]
        loop {
            let v = self.next(false)?;
            if v == 0 {
                return Ok(n);
            }
            if n >= WIDTH {
                return Err(ResourceLimit);
            }
            out[n] = v;
            n += 1;
        }
    }
}

// A stamp belongs to just one RUP check. Its sign is the truth assignment.
struct Assignment {
    values: [i16; WIRES],
    stamp: i16,
    last: usize,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Assignment {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> ({
            let (v, s) = r.unwrap();
            &&& 0 < v <= self.last && v < WIRES
            &&& 0 < self.stamp
            &&& (lit > 0 && v == lit && s == self.stamp || lit < 0 && v == -lit && s == -self.stamp)
        }),
    ))]
    fn decode(&self, lit: i32) -> Result<(usize, i16)> {
        if lit == 0 || lit <= -65536 || lit >= 65536 || self.stamp <= 0 {
            return Err(Proof);
        }
        let v = (if lit < 0 { -lit } else { lit }) as usize;
        if v > self.last {
            return Err(Proof);
        }
        Ok((v, if lit > 0 { self.stamp } else { -self.stamp }))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).stamp==old(self).stamp && final(self).last==old(self).last,
            r.is_ok() ==> lit!=0,
    ))]
    fn assign(&mut self, lit: i32) -> Result<()> {
        let (v, s) = self.decode(lit)?;
        if self.values[v] == self.stamp || self.values[v] == -self.stamp {
            return Err(Proof);
        }
        self.values[v] = s;
        Ok(())
    }

    // A hint must be unit or conflicting. Never propagate from a satisfied
    // clause or choose arbitrarily between unassigned literals.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).stamp==old(self).stamp && final(self).last==old(self).last,
            r.is_ok() && r.unwrap() ==> *final(self) == *old(self),
    ))]
    fn propagate(&mut self, clause: &[i32]) -> Result<bool> {
        let mut unit = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=clause.len(), *self==*old(self),
            decreases clause.len()-i,
        ))]
        while i < clause.len() {
            let lit = clause[i];
            let (v, s) = self.decode(lit)?;
            if self.values[v] == s {
                return Err(Proof);
            }
            if self.values[v] != -s {
                if unit != 0 {
                    return Err(Proof);
                }
                unit = lit;
            }
            i += 1;
        }
        if unit == 0 {
            return Ok(true);
        }
        self.assign(unit)?;
        Ok(false)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(cursor).data == old(cursor).data,
        r.is_ok() ==> old(cursor).pos < final(cursor).pos <= old(cursor).data.len(),
        final(values).stamp == old(values).stamp && final(values).last == old(values).last,
))]
fn check_hints(
    cursor: &mut Tokens<'_>,
    c: &Circuit<'_>,
    values: &mut Assignment,
    offsets: &[u32],
    base: usize,
) -> Result<()> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant cursor.data == old(cursor).data, cursor.pos >= old(cursor).pos,
            values.stamp == old(values).stamp, values.last == old(values).last,
        decreases cursor.data.len() - cursor.pos,
    ))]
    while cursor.pos < cursor.data.len() {
        let hint = cursor.next(true)?;
        if hint <= 0 {
            return Err(Proof);
        }
        let h = hint as usize;
        let conflict = if h <= base {
            let a = c.clause(h)?;
            let n = if a[1] == 0 {
                1
            } else if a[2] == 0 {
                2
            } else {
                3
            };
            values.propagate(a.split_at(n).0)?
        } else {
            let i = h - base - 1;
            if i >= offsets.len() {
                return Err(Proof);
            }
            let mut prev = Tokens {
                data: cursor.data,
                pos: offsets[i] as usize,
            };
            let mut clause = [0; WIDTH];
            let len = prev.literals(&mut clause)?;
            values.propagate(clause.split_at(len).0)?
        };
        if conflict {
            if cursor.next(true)? != 0 {
                return Err(Proof);
            }
            return Ok(());
        }
    }
    Err(Proof)
}

/// Check a concrete satisfying input, then refute filter AND bad for the
/// supplied OC01 circuit. Callers must bind the circuit to the intended claim.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> circuit.len() >= 12 && witness.len() > 0 && 0 < lrat.len() <= 16 * 1024 * 1024,
))]
pub fn verify_finite(circuit: &[u8], witness: &[u8], lrat: &[u8]) -> Result<()> {
    if lrat.len() > LIMIT {
        return Err(ResourceLimit);
    }
    let c = Circuit::parse(circuit)?;
    c.witness(witness)?;
    let base = 4 + 3 * c.gates;
    let mut cursor = Tokens { data: lrat, pos: 0 };
    let mut values = Assignment {
        values: [0; WIRES],
        stamp: 0,
        last: c.inputs + c.gates + 2,
    };
    let mut offsets = [0u32; STEPS];
    let mut count = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant count<=STEPS, cursor.data==lrat, cursor.pos<=lrat.len(),
            base == 4+3*c.gates, c.gates < WIRES, lrat.len() <= LIMIT, witness.len() > 0,
            circuit.len() >= 12,
        decreases STEPS-count,
    ))]
    while cursor.pos < lrat.len() {
        if count == STEPS {
            return Err(ResourceLimit);
        }
        let id = base + count + 1;
        if cursor.next(false)? != id as i32 {
            return Err(Proof);
        }
        offsets[count] = cursor.pos as u32;
        values.stamp = (count + 1) as i16;
        let mut clause = [0; WIDTH];
        let n = cursor.literals(&mut clause)?;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=n<=WIDTH,
            decreases n-i,
        ))]
        while i < n {
            let lit = clause[i];
            if lit <= -65536 || lit >= 65536 {
                return Err(Proof);
            }
            values.assign(-lit)?;
            i += 1;
        }
        check_hints(
            &mut cursor,
            &c,
            &mut values,
            offsets.split_at(count).0,
            base,
        )?;
        if n == 0 {
            return if cursor.pos == lrat.len() {
                Ok(())
            } else {
                Err(Proof)
            };
        }
        count += 1;
    }
    Err(Proof)
}

/// Retained wire IDs after a checked OS01 substitution. The table borrows
/// exactly the map in the plan, so site data cannot alias additional wires.
pub struct WireMap<'a> {
    fixed: usize,
    table: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WireMap<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> 0 < wire < WIRES && r.unwrap() < WIRES,
            r.is_ok() && wire <= self.fixed ==> r.unwrap() == wire,
    ))]
    fn raw(&self, wire: usize) -> Result<usize> {
        if wire == 0 || wire >= WIRES {
            return Err(Proof);
        }
        if wire <= self.fixed {
            return Ok(wire);
        }
        word(self.table, 2 * (wire - self.fixed - 1))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> 0 < wire && 0 < r.unwrap() < WIRES,
    ))]
    fn required(&self, wire: usize) -> Result<usize> {
        let w = self.raw(wire)?;
        if w == 0 {
            return Err(Proof);
        }
        Ok(w)
    }

    /// Deleted wires and IDs outside the original graph have no image.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> wire > 0 && r.unwrap() > 0,
    ))]
    pub fn image(&self, wire: u16) -> Option<u16> {
        match self.required(wire as usize) {
            Ok(w) => Some(w as u16),
            Err(_) => None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Circuit<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> 2 + self.inputs < z < WIRES && 0 < x < z && 0 < y < z,
    ))]
    fn matches_gate(&self, z: usize, x: usize, y: usize) -> Result<()> {
        if self.inputs >= WIRES || z <= 2 + self.inputs {
            return Err(Proof);
        }
        let (a, b, _) = self.gate(z - self.inputs - 3)?;
        if (x == a && y == b) || (x == b && y == a) {
            Ok(())
        } else {
            Err(Proof)
        }
    }

    // The last four gates compare the two templates on ALL inputs.
    // Left gates precede right gates. A primary right output needs no gates.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> ({
            let (left, right, p) = r.unwrap();
            &&& self.filter == 2 && self.bad == p + 3 && self.gates >= 5
            &&& 2 + self.inputs < left < p < WIRES
            &&& 0 < right < p
            &&& (right <= 2 + self.inputs && left + 1 == p ||
                left < right && right + 1 == p)
        }),
    ))]
    fn comparison(&self) -> Result<(usize, usize, usize)> {
        if self.filter != 2 || self.gates < 5 {
            return Err(Proof);
        }
        let i = self.gates - 4;
        let (left, right, p) = self.gate(i)?;
        if left <= self.inputs + 2
            || !(right <= self.inputs + 2 && left + 1 == p || left < right && right + 1 == p)
            || self.bad != p + 3
            || self.gate(i + 1)? != (left, p, p + 1)
            || self.gate(i + 2)? != (right, p, p + 2)
            || self.gate(i + 3)? != (p + 1, p + 2, p + 3)
        {
            return Err(Proof);
        }
        Ok((left, right, p))
    }
}

// Right template inputs use already checked images of earlier old wires.
// Right internal gates live in the new graph and cannot cite left internals.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> 0 < r.unwrap() < WIRES,
))]
fn right_wire(
    bindings: &WireMap<'_>,
    map: &WireMap<'_>,
    inputs: usize,
    left: usize,
    id: usize,
) -> Result<usize> {
    if inputs >= WIRES {
        return Err(Proof);
    }
    let w = bindings.required(id)?;
    if id <= inputs + 2 {
        map.required(w)
    } else if id > left {
        Ok(w)
    } else {
        Err(Proof)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> z > 0 && target > 0,
))]
fn check_site(
    old_graph: &Circuit<'_>,
    new_graph: &Circuit<'_>,
    rule: &Circuit<'_>,
    map: &WireMap<'_>,
    record: &[u8],
    z: usize,
    target: usize,
    left: usize,
    right: usize,
) -> Result<()> {
    let bindings = WireMap {
        fixed: 2,
        table: record,
    };
    if z == 0
        || target == 0
        || bindings.required(left)? != z
        || rule.inputs >= WIRES
        || rule.gates < 5
    {
        return Err(Proof);
    }
    let mut input = 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant rule.inputs < WIRES, 3 <= input <= rule.inputs + 3,
        decreases rule.inputs + 3 - input,
    ))]
    while input <= rule.inputs + 2 {
        let w = bindings.required(input)?;
        if w >= z {
            return Err(Proof);
        }
        map.required(w)?;
        input += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant rule.gates >= 5, i <= rule.gates - 4,
        decreases rule.gates - 4 - i,
    ))]
    while i < rule.gates - 4 {
        let (a, b, t) = rule.gate(i)?;
        let actual = bindings.required(t)?;
        if t <= left {
            if actual > z {
                return Err(Proof);
            }
            old_graph.matches_gate(actual, bindings.required(a)?, bindings.required(b)?)?;
        } else {
            new_graph.matches_gate(
                actual,
                right_wire(&bindings, map, rule.inputs, left, a)?,
                right_wire(&bindings, map, rule.inputs, left, b)?,
            )?;
        }
        i += 1;
    }
    if right_wire(&bindings, map, rule.inputs, left, right)? != target {
        return Err(Proof);
    }
    Ok(())
}

/// Verify one unconditional equivalence, then replay all specified uses.
/// This checks both public roots. Consumers must also remap any other
/// observable wires via the returned table and check the intended claim.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> 4 < plan.len() <= 16 * 1024 * 1024 && before.len() >= 16 &&
        after.len() >= 12 && lemma.len() >= 32 && witness.len() > 0 && lrat.len() > 0,
))]
pub fn verify_substitution<'a>(
    before: &[u8],
    after: &[u8],
    lemma: &[u8],
    witness: &[u8],
    lrat: &[u8],
    plan: &'a [u8],
) -> Result<WireMap<'a>> {
    if plan.len() > LIMIT {
        return Err(ResourceLimit);
    }
    let source = Circuit::parse(before)?;
    let dest = Circuit::parse(after)?;
    let rule = Circuit::parse(lemma)?;
    let (left, right, p) = rule.comparison()?;
    let start = 4 + 2 * source.gates;
    if source.gates == 0
        || source.inputs != dest.inputs
        || plan.len() <= start
        || plan.split_at(4).0 != b"OS01"
    {
        return Err(Proof);
    }
    let (_, data) = plan.split_at(4);
    let (table, mut sites) = data.split_at(2 * source.gates);
    let map = WireMap {
        fixed: source.inputs + 2,
        table,
    };
    if map.required(source.filter)? != dest.filter || map.required(source.bad)? != dest.bad {
        return Err(Proof);
    }
    verify_finite(lemma, witness, lrat)?;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= dest.gates,
        decreases dest.gates - j,
    ))]
    while j < dest.gates {
        dest.gate(j)?;
        j += 1;
    }
    let size = 2 * (p - 2);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= source.gates, size >= 2,
        decreases source.gates - i,
    ))]
    while i < source.gates {
        let (a, b, z) = source.gate(i)?;
        let target = map.raw(z)?;
        if !sites.is_empty() && word(sites, 0)? == z {
            if sites.len() < size {
                return Err(Proof);
            }
            let (site, rest) = sites.split_at(size);
            check_site(
                &source,
                &dest,
                &rule,
                &map,
                site.split_at(2).1,
                z,
                target,
                left,
                right,
            )?;
            sites = rest;
        } else if target != 0 {
            dest.matches_gate(target, map.required(a)?, map.required(b)?)?;
        }
        i += 1;
    }
    if !sites.is_empty() {
        return Err(Proof);
    }
    Ok(map)
}
