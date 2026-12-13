//! Strict, allocation-free verifier for the Omega MM0 profile.
#![no_std]
#![forbid(unsafe_code)]

mod limits;
mod mmb;
mod spec;

pub const GENESIS: &[u8] = include_bytes!("../../../spec/genesis.mm0");

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
#[repr(u8)]
pub enum Error {
    Genesis = 9,
    IllegalDeclaration = 10,
    Witness = 11,
    Proof = 12,
    Syntax = 13,
    ResourceLimit = 14,
}

type Result<T> = core::result::Result<T, Error>;

/// Verify a complete MM0 specification and proof against this build's genesis.
/// No proof or declaration can be imported from another invocation.
pub fn verify_strict(genesis: &[u8], target: &[u8], proof: &[u8]) -> Result<()> {
    if genesis != GENESIS || !target.starts_with(GENESIS) {
        return Err(Error::Genesis);
    }
    spec::check_extensions(&target[GENESIS.len()..])?;
    mmb::verify(target, proof)
}
