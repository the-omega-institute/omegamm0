#![forbid(unsafe_code)]

use omegamm0_core::{verify_finite, verify_strict, verify_substitution, Error, GENESIS};
use sha2::{Digest, Sha256};
use std::{env, fs, process::ExitCode};

// verus-boundary 7d500c7268a4b3d1c40efb34a854c12f9bf3d145c13fc73244c8738654901bc5 Reads OS arguments and files, matches the requested rule digest, calls the verifier and prints file digests.
fn run() -> Result<(), (u8, String)> {
    let mut args = env::args_os().skip(1);
    let usage = || {
        (2, "usage: omegamm0-cli verify --genesis FILE --target FILE --proof FILE --require-witness\n       omegamm0-cli finite --circuit FILE --witness FILE --lrat FILE\n       omegamm0-cli substitute --before FILE --after FILE --map FILE --lemma STEM --sha256 HEX".to_owned())
    };
    let command = args.next().ok_or_else(usage)?;
    let keys: &[&str] = match command.to_str() {
        Some("verify") => &["--genesis", "--target", "--proof"],
        Some("finite") => &["--circuit", "--witness", "--lrat"],
        Some("substitute") => &["--before", "--after", "--map", "--lemma", "--sha256"],
        _ => return Err(usage()),
    };
    let mut paths = vec![None; keys.len()];
    let mut witness = false;
    while let Some(key) = args.next() {
        if command == "verify" && key == "--require-witness" && !witness {
            witness = true;
            continue;
        }
        let slot = keys.iter().position(|k| key == *k).ok_or_else(usage)?;
        if paths[slot].is_some() {
            return Err(usage());
        }
        paths[slot] = Some(args.next().ok_or_else(usage)?);
    }
    if command == "verify" && !witness {
        return Err(usage());
    }
    let arg = |i: usize| paths[i].as_ref().ok_or_else(usage);
    let file =
        |path: &std::ffi::OsString| fs::read(path).map_err(|err| (3, format!("{path:?}: {err}")));
    let read = |i: usize| file(arg(i)?);
    if command == "substitute" {
        let rule = |suffix: &str| {
            let mut path = arg(3)?.clone();
            path.push(suffix);
            file(&path)
        };
        let expected = arg(4)?.to_str().ok_or_else(usage)?;
        let lemma = rule(".ocirc")?;
        let hash = format!("{:x}", Sha256::digest(&lemma));
        if hash != expected {
            return Err((Error::Proof as u8, "RULE_DIGEST_MISMATCH".into()));
        }
        let before = read(0)?;
        let after = read(1)?;
        let plan = read(2)?;
        verify_substitution(
            &before,
            &after,
            &lemma,
            &rule(".witness")?,
            &rule(".lrat")?,
            &plan,
        )
        .map_err(|err| (err as u8, format!("invalid substitution: {err:?}")))?;
        println!(
            "verified before={:x} after={:x} map={:x} lemma={hash}",
            Sha256::digest(&before),
            Sha256::digest(&after),
            Sha256::digest(&plan)
        );
        return Ok(());
    }
    if command == "finite" {
        let circuit = read(0)?;
        let input = read(1)?;
        let lrat = read(2)?;
        verify_finite(&circuit, &input, &lrat)
            .map_err(|err| (err as u8, format!("invalid finite certificate: {err:?}")))?;
        println!(
            "verified circuit={:x} witness={:x} lrat={:x}",
            Sha256::digest(&circuit),
            Sha256::digest(&input),
            Sha256::digest(&lrat)
        );
        return Ok(());
    }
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
