//! Strict, allocation-free verifier for the Omega MM0 profile.
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod finite;
pub use finite::{verify_finite, verify_substitution, WireMap};
mod limits;
mod mmb;
mod reader;
mod spec;

pub const GENESIS: &[u8; include_bytes!("../../../spec/genesis.mm0").len()] =
    include_bytes!("../../../spec/genesis.mm0");

mod stack;
pub use stack::Error;

type Result<T> = core::result::Result<T, Error>;

/// Verify a complete MM0 specification and proof against this build's genesis.
/// No proof or declaration can be imported from another invocation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_ok() ==> genesis@ == GENESIS@ && target@.take(genesis.len() as int) == genesis@,
        r.is_ok() ==> target.len() > genesis.len() && proof.len() >= 48,
))]
pub fn verify_strict(genesis: &[u8], target: &[u8], proof: &[u8]) -> Result<()> {
    if !spec::same(genesis, GENESIS) || target.len() < genesis.len() {
        return Err(Error::Genesis);
    }
    let (prefix, extensions) = target.split_at(genesis.len());
    if !spec::same(prefix, genesis) {
        return Err(Error::Genesis);
    }
    spec::check_extensions(extensions)?;
    mmb::verify(target, proof)
}
