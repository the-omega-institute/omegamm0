#![forbid(unsafe_code)]

use omegamm0_core::{verify_strict, Error, GENESIS};
use sha2::{Digest, Sha256};
use std::{env, fs, process::ExitCode};

// verus-boundary fe79925cbe422c00bf7853f00547ba4c1f8345005bca4cc3fc410927b00e85b9 Reads OS arguments and files, calls the strict verifier and prints file digests.
fn run() -> Result<(), (u8, String)> {
    let mut args = env::args_os().skip(1);
    let usage = || {
        (2, "usage: omegamm0-cli verify --genesis FILE --target FILE --proof FILE --require-witness".to_owned())
    };
    if args.next().as_deref() != Some("verify".as_ref()) {
        return Err(usage());
    }
    let mut paths = [None, None, None];
    let mut witness = false;
    while let Some(key) = args.next() {
        let slot = match key.to_str() {
            Some("--genesis") => 0,
            Some("--target") => 1,
            Some("--proof") => 2,
            Some("--require-witness") if !witness => {
                witness = true;
                continue;
            }
            _ => return Err(usage()),
        };
        if paths[slot].is_some() {
            return Err(usage());
        }
        paths[slot] = Some(args.next().ok_or_else(usage)?);
    }
    if !witness {
        return Err(usage());
    }
    let read = |i: usize| {
        let path = paths[i].as_ref().ok_or_else(usage)?;
        fs::read(path).map_err(|err| (3, format!("{path:?}: {err}")))
    };
    let genesis = read(0)?;
    let target = read(1)?;
    let proof = read(2)?;
    let hash = Sha256::digest(&genesis);
    if hash != Sha256::digest(GENESIS) || !target.starts_with(&genesis) {
        return Err((9, "GENESIS_MISMATCH".into()));
    }
    verify_strict(&genesis, &target, &proof).map_err(|err| {
        let message = match err {
            Error::IllegalDeclaration => "ILLEGAL_AXIOM_INJECTION",
            Error::Witness => "MISSING_WITNESS_PROOF",
            Error::Proof => "INVALID_PROOF",
            Error::Syntax => "INVALID_SPECIFICATION",
            Error::ResourceLimit => "RESOURCE_LIMIT",
            Error::Genesis => "GENESIS_MISMATCH",
        };
        (err as u8, message.to_owned())
    })?;
    println!(
        "verified genesis={hash:x} target={:x} proof={:x}",
        Sha256::digest(&target),
        Sha256::digest(&proof)
    );
    Ok(())
}

// verus-boundary 7b2e5994c4e26c8a1a66c7561a94e771cdf968b097894c9532384a19b8b7d8a1 Maps the verifier result to process exit status and stderr.
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, message)) => {
            eprintln!("{message}");
            ExitCode::from(code)
        }
    }
}
