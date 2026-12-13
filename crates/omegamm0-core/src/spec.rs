//! Omega profile: identifiers, explicit prefix expressions, no notation or imports.
use crate::{Error, Result};
use Error::{IllegalDeclaration, Syntax, Witness};

#[derive(Clone, Copy)]
pub struct Tokens<'a>(pub &'a [u8]);

fn ident(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

impl<'a> Tokens<'a> {
    pub fn next(&mut self) -> Result<&'a [u8]> {
        loop {
            self.0 = self.0.trim_ascii_start();
            if !self.0.starts_with(b"--") {
                break;
            }
            let n = self
                .0
                .iter()
                .position(|&c| c == b'\n')
                .unwrap_or(self.0.len());
            self.0 = &self.0[n..];
        }
        let Some(&c) = self.0.first() else {
            return Ok(&[]);
        };
        let n = if ident(c) {
            self.0
                .iter()
                .position(|&x| !ident(x))
                .unwrap_or(self.0.len())
        } else if b"{}():;>$=".contains(&c) {
            1
        } else {
            return Err(Syntax);
        };
        let (token, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(token)
    }

    pub fn take(&mut self, want: &[u8]) -> Result<bool> {
        let mut copy = *self;
        if copy.next()? != want {
            return Ok(false);
        }
        *self = copy;
        Ok(true)
    }

    pub fn need(&mut self, want: &[u8]) -> Result<()> {
        if self.take(want)? {
            Ok(())
        } else {
            Err(Syntax)
        }
    }

    pub fn name(&mut self) -> Result<&'a [u8]> {
        let n = self.next()?;
        match n.first() {
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'_') => Ok(n),
            _ => Err(Syntax),
        }
    }
}

pub fn sort(t: &mut Tokens<'_>) -> Result<u8> {
    match t.name()? {
        b"wff" => Ok(0),
        b"nat" => Ok(1),
        b"vec" => Ok(2),
        _ => Err(Syntax),
    }
}

// Pairing is a naming constraint. Both sides must separately pass the VM.
pub fn check_extensions(data: &[u8]) -> Result<()> {
    let mut t = Tokens(data);
    let mut pending = None;
    let mut proved = false;
    loop {
        let kind = t.next()?;
        if kind.is_empty() {
            break;
        }
        if kind != b"def" && kind != b"theorem" {
            return Err(IllegalDeclaration);
        }
        let name = t.name()?;
        if kind == b"theorem" {
            proved = true;
            if let Some(stem) = name.strip_suffix(b"_witness") {
                if stem.is_empty() || pending.replace(stem).is_some() {
                    return Err(Witness);
                }
            } else if let Some(stem) = name.strip_suffix(b"_sound") {
                if pending.take() != Some(stem) {
                    return Err(Witness);
                }
            }
        }
        loop {
            match t.next()? {
                b";" => break,
                b"" => return Err(Syntax),
                _ => {}
            }
        }
    }
    if pending.is_some() {
        return Err(Witness);
    }
    if !proved {
        return Err(Syntax);
    }
    Ok(())
}
