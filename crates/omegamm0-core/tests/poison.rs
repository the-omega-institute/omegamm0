use omegamm0_core::{verify_strict, Error, GENESIS};
use std::{hint::black_box, time::Instant};

const SPEC: &[u8] = include_bytes!("../../../tests/smoke.mm0");
const GOOD: &[u8] = include_bytes!("../../../tests/poison_pills/smoke.mmb");

#[test]
fn zero_axiom_policy() {
    assert_eq!(verify_strict(GENESIS, SPEC, GOOD), Ok(()));
    assert_eq!(verify_strict(SPEC, SPEC, GOOD), Err(Error::Genesis));
    for decl in [
        "axiom cheat (p: wff): $ p $;",
        "sort anything;",
        "term truth: wff;",
        "import x;",
    ] {
        let target = [SPEC, b"\n-- harmless comment\n", decl.as_bytes()].concat();
        assert_eq!(
            verify_strict(GENESIS, &target, GOOD),
            Err(Error::IllegalDeclaration)
        );
    }
    let original = std::str::from_utf8(SPEC).unwrap();
    for (from, to) in [
        ("add_witness", "wrong_witness"),
        ("add_sound", "other"),
        ("add_witness", "other"),
        ("add_sound", "add_witness"),
    ] {
        let target = original.replace(from, to);
        assert_eq!(
            verify_strict(GENESIS, target.as_bytes(), GOOD),
            Err(Error::Witness)
        );
    }
    for (from, to) in [
        ("a100 n0 dead", "a101 n0 dead"),
        ("claim ( b1 n0 )", "claim ( b0 n0 )"),
        ("add_witness:", "add_witness {x: nat}:"),
        ("$ claim ( b1 n0 ) $ > ", ""),
    ] {
        let target = original.replace(from, to);
        assert_ne!(target, original);
        assert!(verify_strict(GENESIS, target.as_bytes(), GOOD).is_err());
    }
}

#[test]
fn only_the_declared_theorem_encoding_survives() {
    // The first theorem has a one-byte length and no padding. All 256
    // tags exercise both the opcode and the encoded width against this body.
    let mut candidate = GOOD.to_vec();
    assert_eq!(candidate[0x406], 0x46);
    for tag in 0..=u8::MAX {
        candidate[0x406] = tag;
        assert_eq!(
            verify_strict(GENESIS, SPEC, &candidate).is_ok(),
            tag == 0x46,
            "theorem with tag {tag:#04x}"
        );
    }
}

// Repeat the first smoke theorem with distinct names. Keep the original
// term table, unifier, and proof instructions, relocating the table pointers.
fn repeated(count: usize) -> (String, Vec<u8>) {
    use std::fmt::Write;
    let mut spec = std::str::from_utf8(GENESIS).unwrap().to_owned();
    let mut proof = GOOD[..0x358].to_vec();
    let plans = proof.len() + count * 8;
    proof[12..16].copy_from_slice(&(count as u32).to_le_bytes());
    proof[24..28].copy_from_slice(&((plans + count * 16) as u32).to_le_bytes());
    for i in 0..count {
        writeln!(
            spec,
            "theorem sample{i}: $ claim ( b1 n0 ) $ > $ claim ( a100 n0 dead ) $;"
        )
        .unwrap();
        proof.extend_from_slice(&[0; 4]);
        proof.extend_from_slice(&((plans + 16 * i) as u32).to_le_bytes());
    }
    for _ in 0..count {
        proof.extend_from_slice(&GOOD[0x368..0x378]);
    }
    proof.extend_from_slice(&GOOD[0x388..0x406]);
    for _ in 0..count {
        proof.extend_from_slice(&GOOD[0x406..0x41e]);
    }
    proof.extend_from_slice(&[0; 5]);
    (spec, proof)
}

#[test]
fn repeated_theorems_still_check_every_input() {
    let (spec, proof) = repeated(3);
    assert_eq!(verify_strict(GENESIS, spec.as_bytes(), &proof), Ok(()));
    let last = spec.rfind("theorem").unwrap();
    for (from, to) in [
        ("sample2", "sample0"),
        ("b1 n0", "b0 n0"),
        ("a100", "a101"),
        (";", ","),
    ] {
        let text = format!("{}{}", &spec[..last], spec[last..].replace(from, to));
        assert_ne!(text, spec);
        assert!(
            verify_strict(GENESIS, text.as_bytes(), &proof).is_err(),
            "{from}"
        );
    }
    // Toggle bit 6 in the plan to preserve the six-bit table index.
    let plans = 0x358 + 3 * 8;
    let bodies = plans + 3 * 16 + (0x406 - 0x388);
    for off in [
        plans + 2 * 16 + 7,
        bodies + 2 * 24 + 2,
        bodies + 2 * 24 + 21,
    ] {
        let mut wrong = proof.clone();
        wrong[off] ^= 0x40;
        assert!(
            verify_strict(GENESIS, spec.as_bytes(), &wrong).is_err(),
            "offset {off}"
        );
    }
    // Different spacing changes the consumed byte count but not the conversion.
    let spaced = spec.replace("sample1:", "sample1:\n-- ; ignored\n");
    assert_eq!(verify_strict(GENESIS, spaced.as_bytes(), &proof), Ok(()));
}

#[test]
fn workspace_boundaries() {
    for count in [512 - 24, 512 - 24 + 1, 4096 - 24, 4096 - 24 + 1] {
        let (spec, proof) = repeated(count);
        let expected = if count + 24 > 4096 {
            Err(Error::ResourceLimit)
        } else {
            Ok(())
        };
        assert_eq!(
            verify_strict(GENESIS, spec.as_bytes(), &proof),
            expected,
            "{count}"
        );
    }
    let commented = std::str::from_utf8(SPEC)
        .unwrap()
        .replace("add_witness:", "add_witness: -- ; axiom hidden: fake;\n");
    assert_eq!(verify_strict(GENESIS, commented.as_bytes(), GOOD), Ok(()));
    let injected = format!("{commented}axiom cheat: $ claim n0 $;");
    assert_eq!(
        verify_strict(GENESIS, injected.as_bytes(), GOOD),
        Err(Error::IllegalDeclaration)
    );
}

#[test]
fn structural_rejections() {
    for i in 0..GOOD.len() {
        assert!(
            verify_strict(GENESIS, SPEC, &GOOD[..i]).is_err(),
            "prefix {i}"
        );
    }
    // First theorem, first instruction, conversion, unfolding and unification.
    for (offset, old, new) in [
        (0x406, 0x46, 0x42), // axiom
        (0x406, 0x46, 0x4e), // hidden declaration
        (0x408, 0x11, 0x20), // sorry
        (0x408, 0x11, 0x18), // stack underflow
        (0x417, 0x17, 0x16), // extra hypothesis
        (0x41b, 0x1b, 0x18), // skip unfold
        (0x172, 0x32, 0x33), // dummy instead of argument
        (0x36f, 0x36, 0x00), // missing hypothesis
        (0x107, 0x01, 0x81), // bound variable
        (0x10, 48, 49),      // offset
        (0x28, 4, 0),        // wrong provable sort
    ] {
        let mut mutant = GOOD.to_vec();
        assert_eq!(mutant[offset], old);
        mutant[offset] = new;
        assert!(
            verify_strict(GENESIS, SPEC, &mutant).is_err(),
            "offset {offset:x}"
        );
    }
}

#[test]
fn ten_thousand_invalid_references() {
    let dir = std::env::var_os("OMEGA_MUTATION_DIR").map(std::path::PathBuf::from);
    let mut mutant = GOOD.to_vec();
    // Replace three bytes at an instruction boundary by one 16-bit operand.
    // Exercise proof heap, term, unification heap and unification term lookups.
    for (family, (offset, opcode)) in [(0x408, 0x92), (0x420, 0x90), (0x368, 0xb2), (0x378, 0xb0)]
        .into_iter()
        .enumerate()
    {
        for i in 0..2500u16 {
            mutant[offset] = opcode;
            mutant[offset + 1..offset + 3].copy_from_slice(&(256 + i).to_le_bytes());
            assert_eq!(verify_strict(GENESIS, SPEC, &mutant), Err(Error::Proof));
            if let Some(root) = &dir {
                std::fs::write(
                    root.join(format!("{}.mmb", family * 2500 + i as usize)),
                    &mutant,
                )
                .unwrap();
            }
        }
        mutant.copy_from_slice(GOOD);
    }
}

#[test]
fn measure_complete_verification() {
    measure(SPEC, GOOD);
    if let Some(pairs) = std::env::var_os("OMEGA_BENCH_PAIRS") {
        for pair in std::env::split_paths(&pairs) {
            measure(
                &std::fs::read(pair.with_extension("mm0")).unwrap(),
                &std::fs::read(pair.with_extension("mmb")).unwrap(),
            );
        }
    }
}

fn measure(spec: &[u8], proof: &[u8]) {
    let start = Instant::now();
    let rounds = if cfg!(debug_assertions) { 10 } else { 2000 };
    for _ in 0..rounds {
        verify_strict(black_box(GENESIS), black_box(spec), black_box(proof)).unwrap();
    }
    let elapsed = start.elapsed();
    eprintln!(
        "{} x {} MMB bytes in {:?}, {:.2} MB/s including text checks",
        rounds,
        proof.len(),
        elapsed,
        (rounds * proof.len()) as f64 / elapsed.as_secs_f64() / 1e6
    );
}

#[test]
fn formula_token_boundaries() {
    let src = std::str::from_utf8(SPEC).unwrap();
    let original = "( a100 n0 dead )";
    for equivalent in [
        "(a100 n0 dead)",
        "(\ta100\nn0  dead\r)",
        "( -- ignore ; and )\na100 n0 -- ignore a101\ndead )",
        "( a100 n0 dead -- end\n )",
    ] {
        let spec = src.replace(original, equivalent);
        assert_ne!(spec, src);
        assert_eq!(
            verify_strict(GENESIS, spec.as_bytes(), GOOD),
            Ok(()),
            "{equivalent}"
        );
    }
    for invalid in [
        "( a100x n0 dead )",
        "( a100 n0dead )",
        "( a100 n0 dead0 )",
        "( a100 n0 dead ) )",
        "( a100 n0 dead",
        "( a100 n0 -- dead )\n )",
        "( a100 n0 dead ) extra",
        "( a100 n0 dead --",
    ] {
        let spec = src.replace(original, invalid);
        assert!(
            verify_strict(GENESIS, spec.as_bytes(), GOOD).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn punctuation_and_comments_do_not_hide_declarations() {
    let src = std::str::from_utf8(SPEC).unwrap();
    let boundary = "$ > $";
    for separator in ["$>$", "$ \t>\r\n$", "$-- ; axiom hidden: $ p $;\n>-- ;\n$"] {
        let changed = src.replace(boundary, separator);
        assert_ne!(changed, src);
        assert_eq!(verify_strict(GENESIS, changed.as_bytes(), GOOD), Ok(()));
    }
    let before_end = src.trim_end().strip_suffix(';').unwrap();
    for tail in ["", "-- ;", " -- ;\n", " -;"] {
        let changed = format!("{before_end}{tail}");
        assert_eq!(
            verify_strict(GENESIS, changed.as_bytes(), GOOD),
            Err(Error::Syntax)
        );
    }
    let injected = format!("{before_end}-- ;\n;-- ;\naxiom hidden: $ p $;");
    assert_eq!(
        verify_strict(GENESIS, injected.as_bytes(), GOOD),
        Err(Error::IllegalDeclaration)
    );
}
