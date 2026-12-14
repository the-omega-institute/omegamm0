//! Omega profile with explicit prefix expressions and no notation or imports.
use crate::Error;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use Error::{IllegalDeclaration, Syntax, Witness};
type Result<T> = core::result::Result<T, Error>;

#[derive(Clone, Copy)]
pub struct Tokens<'a>(pub &'a [u8]);

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == ((48 <= c <= 57) || (65 <= c <= 90) || (97 <= c <= 122) || c == 95),
))]
fn ident(c: u8) -> bool {
    (b'0' <= c && c <= b'9') || (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z') || c == b'_'
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (c == 123 || c == 125 || c == 40 || c == 41 || c == 58 || c == 59 || c == 62 || c == 36 || c == 61),
))]
fn punctuation(c: u8) -> bool {
    matches!(
        c,
        b'{' | b'}' | b'(' | b')' | b':' | b';' | b'>' | b'$' | b'='
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Tokens<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() ==> r.unwrap().len() + final(self).0.len() <= old(self).0.len(),
            r.is_ok() ==> (r.unwrap()@ + final(self).0@) =~= old(self).0@.skip(
                old(self).0.len() - r.unwrap().len() - final(self).0.len()),
            r.is_ok() && r.unwrap().len() == 0 ==> final(self).0.len() == 0,
            r.is_err() ==> r.unwrap_err() == Syntax,
    ))]
    pub fn next(&mut self) -> Result<&'a [u8]> {
        let bytes = self.0;
        let mut i = 0;
        let mut comment = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= bytes.len(),
            decreases bytes.len() - i,
        ))]
        while i < bytes.len() {
            let c = bytes[i];
            if comment {
                comment = c != b'\n';
            } else if c == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
                comment = true;
            } else if !(c == b' ' || c == 9 || c == 10 || c == 12 || c == 13) {
                break;
            }
            i += 1;
        }
        let (_, tail) = bytes.split_at(i);
        self.0 = tail;
        if tail.len() == 0 {
            return Ok(tail);
        }
        let c = tail[0];
        let mut n = 1;
        if ident(c) {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant 1 <= n <= tail.len(),
                decreases tail.len() - n,
            ))]
            while n < tail.len() && ident(tail[n]) {
                n += 1;
            }
        } else if !punctuation(c) {
            return Err(Syntax);
        }
        let (token, rest) = tail.split_at(n);
        self.0 = rest;
        Ok(token)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == Ok::<bool, Error>(true) ==> final(self).0.len() + want.len() <= old(self).0.len(),
            r != Ok::<bool, Error>(true) ==> *final(self) == *old(self),
            r.is_err() ==> r.unwrap_err() == Syntax,
    ))]
    pub fn take(&mut self, want: &[u8]) -> Result<bool> {
        // Punctuation is always a token by itself, even without spaces.
        if want.len() == 1 && punctuation(want[0]) {
            let i = if self.0.first() == Some(&b' ') { 1 } else { 0 };
            if i < self.0.len() && self.0[i] == want[0] {
                self.0 = self.0.split_at(i + 1).1;
                return Ok(true);
            }
        }
        let mut copy = *self;
        let got = copy.next()?;
        if !same(got, want) {
            return Ok(false);
        }
        *self = copy;
        Ok(true)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() ==> final(self).0.len() + want.len() <= old(self).0.len(),
            r.is_err() ==> r.unwrap_err() == Syntax && *final(self) == *old(self),
    ))]
    pub fn need(&mut self, want: &[u8]) -> Result<()> {
        if self.take(want)? {
            Ok(())
        } else {
            Err(Syntax)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() ==> r.unwrap().len() > 0 && final(self).0.len() < old(self).0.len(),
            r.is_ok() ==> (65 <= r.unwrap()@[0] <= 90 || 97 <= r.unwrap()@[0] <= 122 || r.unwrap()@[0] == 95),
            r.is_err() ==> r.unwrap_err() == Syntax,
    ))]
    pub fn name(&mut self) -> Result<&'a [u8]> {
        let n = self.next()?;
        if n.len() > 0 && matches!(n[0], b'a'..=b'z' | b'A'..=b'Z' | b'_') {
            Ok(n)
        } else {
            Err(Syntax)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a@ =~= b@),
))]
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a == b
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (name.len() >= suffix.len() && name@.skip(name.len() - suffix.len()) == suffix@),
        r.is_some() ==> r.unwrap()@ == name@.take(name.len() - suffix.len()),
))]
fn strip<'a>(name: &'a [u8], suffix: &[u8]) -> Option<&'a [u8]> {
    if name.len() < suffix.len() {
        return None;
    }
    let (stem, end) = name.split_at(name.len() - suffix.len());
    if same(end, suffix) {
        Some(stem)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_ok() ==> r.unwrap() < 3 && final(t).0.len() < old(t).0.len(),
        r.is_err() ==> r.unwrap_err() == Syntax,
))]
pub fn sort(t: &mut Tokens<'_>) -> Result<u8> {
    let s = t.name()?;
    if same(s, b"wff") {
        Ok(0)
    } else if same(s, b"nat") {
        Ok(1)
    } else if same(s, b"vec") {
        Ok(2)
    } else {
        Err(Syntax)
    }
}

// Bitwise OR lets the compiler compare all sixteen bytes at once.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.len() >= 16,
    ensures r == (exists |i: int| 0 <= i < 16 && s@[i] == c),
))]
fn contains16(s: &[u8], c: u8) -> bool {
    (s[0] == c)
        | (s[1] == c)
        | (s[2] == c)
        | (s[3] == c)
        | (s[4] == c)
        | (s[5] == c)
        | (s[6] == c)
        | (s[7] == c)
        | (s[8] == c)
        | (s[9] == c)
        | (s[10] == c)
        | (s[11] == c)
        | (s[12] == c)
        | (s[13] == c)
        | (s[14] == c)
        | (s[15] == c)
}

// A converted expression may have one hypothesis. The VM checks its body.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_ok() ==> data.len() >= 9,
        r.is_err() ==> r.unwrap_err() == IllegalDeclaration || r.unwrap_err() == Witness || r.unwrap_err() == Syntax,
))]
pub fn check_extensions(data: &[u8]) -> Result<()> {
    let mut t = Tokens(data);
    let mut pending: Option<&[u8]> = None;
    let mut proved = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t.0.len() <= data.len(),
            proved ==> data.len() >= 9,
            pending.is_some() ==> pending.unwrap().len() > 0,
        decreases t.0.len(),
    ))]
    loop {
        let kind = t.next()?;
        if kind.len() == 0 {
            break;
        }
        let theorem = is_theorem(kind)?;
        let name = t.name()?;
        if theorem {
            proved = true;
            pending = pair(pending, strip(name, b"_witness"), strip(name, b"_sound"))?;
        }
        skip_body(&mut t)?;
    }
    if pending.is_some() {
        return Err(Witness);
    }
    if !proved {
        return Err(Syntax);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_ok() ==> final(t).0.len() < old(t).0.len(),
        r.is_err() ==> r.unwrap_err() == Syntax,
))]
fn skip_body(t: &mut Tokens<'_>) -> Result<()> {
    // The VM parses every token. Here we only need the statement boundary.
    let bytes = t.0;
    let mut i = 0;
    let mut scan_blocks = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), bytes.len() == old(t).0.len(),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        // A dash at the end of a block may begin a comment across the boundary.
        if scan_blocks && bytes.len() - i >= 16 {
            let rest = &bytes[i..];
            if !(contains16(rest, b';') | contains16(rest, b'-')) {
                i += 16;
                continue;
            }
            scan_blocks = false;
        }
        let c = bytes[i];
        i += 1;
        if c == b';' {
            t.0 = bytes.split_at(i).1;
            return Ok(());
        }
        if c == b'-' && i < bytes.len() && bytes[i] == b'-' {
            scan_blocks = true;
            #[cfg(verus_keep_ghost)]
            let start = i;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant start <= i <= bytes.len(), bytes.len() == old(t).0.len(),
                decreases bytes.len() - i,
            ))]
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        }
    }
    Err(Syntax)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_err() ==> r.unwrap_err() == Witness,
        witness.is_some() ==> (
            r.is_ok() == (pending.is_none() && witness.unwrap().len() > 0)
            && (r.is_ok() ==> r.unwrap() == witness)
        ),
        witness.is_none() && sound.is_some() ==> (
            r.is_ok() == (pending.is_some() && pending.unwrap()@ == sound.unwrap()@)
            && (r.is_ok() ==> r.unwrap().is_none())
        ),
        witness.is_none() && sound.is_none() ==> r == Ok::<Option<&[u8]>, Error>(pending),
))]
fn pair<'a>(
    pending: Option<&'a [u8]>,
    witness: Option<&'a [u8]>,
    sound: Option<&[u8]>,
) -> Result<Option<&'a [u8]>> {
    if let Some(stem) = witness {
        if stem.len() == 0 || pending.is_some() {
            return Err(Witness);
        }
        return Ok(Some(stem));
    }
    if let Some(stem) = sound {
        return match pending {
            Some(expected) if same(expected, stem) => Ok(None),
            _ => Err(Witness),
        };
    }
    Ok(pending)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r == Ok::<bool, Error>(true)) == (kind@ == b"theorem"@),
        (r == Ok::<bool, Error>(false)) == (kind@ == b"def"@),
        r.is_err() ==> r.unwrap_err() == IllegalDeclaration,
))]
fn is_theorem(kind: &[u8]) -> Result<bool> {
    if same(kind, b"theorem") {
        Ok(true)
    } else if same(kind, b"def") {
        Ok(false)
    } else {
        Err(IllegalDeclaration)
    }
}
