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

// Append copies of a000 after all 24 terms. Each header shifts term
// data by 8 bytes. The theorem table moves by 8 + 32 per copy.
fn copies(count: usize) -> Vec<u8> {
    let mut proof = GOOD.to_vec();
    proof.splice(0x406..0x406, GOOD[0x39e..0x3a4].repeat(count));
    proof.splice(0x358..0x358, GOOD[0x158..0x178].repeat(count));
    let mut headers = Vec::new();
    for i in 0..count {
        headers.extend([2, 0, 129, 0]);
        headers.extend(((0x358 + count * 8 + i * 32) as u32).to_le_bytes());
    }
    proof.splice(0xf0..0xf0, headers);
    proof[8..12].copy_from_slice(&((24 + count) as u32).to_le_bytes());
    let th = 0x358 + 40 * count;
    for i in (0x34..0xf0).step_by(8).chain([20, 24, th + 4, th + 12]) {
        let ptr = u32::from_le_bytes(proof[i..i + 4].try_into().unwrap());
        let delta = count as u32 * if (0x34..0xf0).contains(&i) { 8 } else { 40 };
        proof[i..i + 4].copy_from_slice(&(ptr + delta).to_le_bytes());
    }
    proof
}

#[test]
fn compact_workspace_restarts_and_checks_the_entire_suffix() {
    for count in [8, 9] {
        let proof = copies(count);
        assert!(proof.len() <= 2048);
        let mut spec = std::str::from_utf8(GENESIS).unwrap().to_owned();
        for i in 0..count {
            spec.push_str(&format!("def copy{i} (l _h: nat): nat = $ b0 l $;\n"));
        }
        spec.push_str(std::str::from_utf8(&SPEC[GENESIS.len()..]).unwrap());
        assert_eq!(verify_strict(GENESIS, spec.as_bytes(), &proof), Ok(()));
        let duplicate = spec.replace(&format!("copy{} ", count - 1), "copy0 ");
        assert_eq!(verify_strict(GENESIS, duplicate.as_bytes(), &proof), Err(Error::Syntax));
        let mut truncated = proof;
        truncated.pop();
        assert_eq!(verify_strict(GENESIS, spec.as_bytes(), &truncated), Err(Error::Proof));
    }
}

#[test]
fn repeated_definition_rechecks_scope_signature_and_body() {
    let proof = copies(1);
    let declaration = "def copy (l _h: nat): nat = $ b0 l $;";
    let verify = |line: &str, bytes: &[u8]| {
        let source = [
            GENESIS.as_slice(),
            line.as_bytes(),
            b"\n",
            &SPEC[GENESIS.len()..],
        ]
        .concat();
        verify_strict(GENESIS, &source, bytes)
    };
    assert_eq!(verify(declaration, &proof), Ok(()));
    assert_eq!(
        verify(&declaration.replace("copy", "l"), &proof),
        Err(Error::Syntax)
    );
    assert_eq!(
        verify(&declaration.replace("copy", "_h"), &proof),
        Err(Error::Syntax)
    );
    assert_eq!(
        verify(&declaration.replace("copy", "s010"), &proof),
        Err(Error::Syntax)
    );
    assert!(verify(&declaration.replace("b0 l", "b1 l"), &proof).is_err());
    assert_eq!(
        verify(&declaration.replace("b0 l", "b0   l"), &proof),
        Ok(())
    );
    // Unused argument sort, unification instruction in the same slot,
    // and applied constructor in the definition body, respectively.
    for (at, from, to) in [(0x36f, 1, 2), (0x379, 1, 5), (0x432, 1, 2)] {
        let mut wrong = proof.clone();
        assert_eq!(wrong[at], from);
        wrong[at] = to;
        assert!(verify(declaration, &wrong).is_err(), "offset {at:x}");
    }
}

#[test]
fn colliding_declaration_names_are_compared_in_full() {
    // The last two bytes have equal base-31 hashes: 31 * 'A' + 'a' == 31 * 'B' + 'B'.
    for count in [3, 512 - 24 + 1, 4096 - 24] {
        let (spec, proof) = repeated(count);
        let spec = spec.replace("sample0:", "prefixAa:").replace("sample1:", "prefixBB:");
        assert_eq!(verify_strict(GENESIS, spec.as_bytes(), &proof), Ok(()));
        for name in ["prefixAa", "prefixBB", "n0"] {
            let bad = spec.replace(&format!("sample{}:", count - 1), &format!("{name}:"));
            assert_eq!(verify_strict(GENESIS, bad.as_bytes(), &proof), Err(Error::Syntax));
        }
    }
}

#[test]
fn duplicates_anywhere_in_a_long_collision_chain_are_rejected() {
    // Each pair contributes the same base-31 hash in either spelling.
    let name = |i: usize| {
        (0..9)
            .map(|bit| if i & (1 << bit) == 0 { "Aa" } else { "BB" })
            .collect::<String>()
    };
    for count in [256, 512] {
        let (mut spec, proof) = repeated(count);
        for i in 0..count {
            spec = spec.replacen(&format!("sample{i}:"), &format!("{}:", name(i)), 1);
        }
        assert_eq!(verify_strict(GENESIS, spec.as_bytes(), &proof), Ok(()));
        for duplicate in [0, count / 2, count - 2] {
            let bad = spec.replace(&name(count - 1), &name(duplicate));
            assert_eq!(verify_strict(GENESIS, bad.as_bytes(), &proof), Err(Error::Syntax));
        }
    }
}

#[test]
fn workspace_boundaries() {
    for count in [22, 23, 512 - 24, 512 - 24 + 1, 4096 - 24, 4096 - 24 + 1] {
        let (spec, proof) = repeated(count);
        assert_eq!(proof.len() <= 2048, count == 22);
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

#[test]
fn extension_boundaries_across_scan_blocks() {
    let src = std::str::from_utf8(SPEC).unwrap();
    for pad in 0..32 {
        let whitespace = " ".repeat(pad);
        let split = src.replacen(" > ", &format!("{whitespace}-- ; axiom hidden ;\n > "), 1);
        assert_eq!(verify_strict(GENESIS, split.as_bytes(), GOOD), Ok(()));
        let injected = src.replacen(
            "dead ) $;",
            &format!("dead ) ${whitespace}; axiom cheat;"),
            1,
        );
        assert_eq!(
            verify_strict(GENESIS, injected.as_bytes(), GOOD),
            Err(Error::IllegalDeclaration)
        );
        let missing = src.replacen(
            "dead ) $;",
            &format!("dead ) ${whitespace}; theorem oops_sound: z;"),
            1,
        );
        assert_eq!(
            verify_strict(GENESIS, missing.as_bytes(), GOOD),
            Err(Error::Witness)
        );
    }
}
