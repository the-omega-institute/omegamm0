use omegamm0_core::{verify_finite, verify_substitution, Error};

fn circuit(bits: u16, gates: &[(u16, u16)], filter: u16, bad: u16) -> Vec<u8> {
    let mut c = b"OC01".to_vec();
    for n in [bits, gates.len() as u16, filter, bad] {
        c.extend(n.to_le_bytes());
    }
    for &(a, b) in gates {
        c.extend(a.to_le_bytes());
        c.extend(b.to_le_bytes());
    }
    c
}

#[test]
fn a_single_witness_cannot_refute_a_counterexample() {
    // The filter is true. x=0 satisfies the claim but x=1 violates it.
    let c = circuit(1, &[], 2, 3);
    assert_eq!(verify_finite(&c, &[0], b"5 0 1 4 0\n"), Err(Error::Proof));
    assert_eq!(verify_finite(&c, &[1], b"5 0 1 4 0\n"), Err(Error::Witness));
    let vacuous = circuit(1, &[], 1, 1);
    assert_eq!(
        verify_finite(&vacuous, &[0], b"5 0 1 4 0\n"),
        Err(Error::Witness)
    );
}

#[test]
fn truth_table_and_packed_bit_order() {
    let c = circuit(2, &[(3, 4)], 5, 1);
    for w in 0..4u8 {
        assert_eq!(verify_finite(&c, &[w], b"8 0 1 7 0\n").is_ok(), w != 3);
    }
    let c = circuit(9, &[(3, 11)], 12, 1);
    assert_eq!(verify_finite(&c, &[1, 0], b"8 0 1 7 0\n"), Ok(()));
    for w in [&[1, 1][..], &[1, 2], &[1], &[0, 0, 0]] {
        assert_eq!(verify_finite(&c, w, b"8 0 1 7 0\n"), Err(Error::Witness));
    }
}

#[test]
fn unit_hints_use_the_actual_circuit() {
    let c = circuit(1, &[(3, 3)], 3, 4);
    let good = b"8 0 6 7 5 0\n";
    assert_eq!(verify_finite(&c, &[1], good), Ok(()));
    for n in 0..good.len() {
        assert!(verify_finite(&c, &[1], &good[..n]).is_err());
    }
    for n in 0..c.len() {
        assert!(verify_finite(&c[..n], &[1], good).is_err());
    }
    for gate in [(3, 0), (3, 4), (3, 5), (0, 3), (4, 3)] {
        assert!(verify_finite(&circuit(1, &[gate], 3, 4), &[1], good).is_err());
    }
    for bad in [
        "8 0 5 6 7 0\n",
        "8 0 6 7 0\n",
        "8 0 6 6 7 5 0\n",
        "8 0 6 7 5 1 0\n",
        "8 0 6 7 5 0\n9 0 6 7 5 0\n",
        "8 0 8 0\n",
        "8 0 -1 0\n",
        "7 0 6 7 5 0\n",
        "8 0 6 7 5 0\n ",
        "8 0 6 7 05 0\n",
        "8 0 6 7 5 -0\n",
        "8 0 6 7 5 0\r\n",
        "8 0 6 7 5  0\n",
        "8 0 6 7 5 0 ",
        "8 0 6 7 5 0\n\n",
        "8 3 -3 0 6 0\n9 0 6 7 5 0\n",
        "8 0 4294967302 7 5 0\n",
    ] {
        assert!(verify_finite(&c, &[1], bad.as_bytes()).is_err(), "{bad:?}");
    }
}

#[test]
fn checked_lemmas_can_be_reused() {
    // 4 = !x, 5 = !(x & !x), 6 = !5. Derive unit 5, then refute 6.
    let c = circuit(1, &[(3, 3), (3, 4), (5, 5)], 2, 6);
    for bit in [0, 1] {
        assert_eq!(
            verify_finite(&c, &[bit], b"14 5 0 6 7 5 0\n15 0 14 13 11 0\n"),
            Ok(())
        );
    }
    for proof in [
        "14 5 0 6 7 5 0\n",
        "14 5 0 6 7 14 0\n15 0 14 13 11 0\n",
        "14 -5 0 6 7 5 0\n15 0 14 13 11 0\n",
        "14 0 14 0\n",
    ] {
        assert!(verify_finite(&c, &[0], proof.as_bytes()).is_err());
    }
}

#[test]
fn circuit_and_proof_limits() {
    let valid = b"5 0 1 4 0\n";
    for c in [
        circuit(0, &[], 2, 1),
        circuit(1, &[], 4, 1),
        circuit(1, &[], 2, 0),
    ] {
        assert_eq!(verify_finite(&c, &[0], valid), Err(Error::Proof));
    }
    let max = circuit(65533, &[], 2, 1);
    assert_eq!(verify_finite(&max, &[0; 8192], valid), Ok(()));
    assert_eq!(
        verify_finite(&circuit(65534, &[], 2, 1), &[0; 8192], valid),
        Err(Error::ResourceLimit)
    );
    let wide = format!("5 {}0 1 4 0\n", "3 ".repeat(129));
    assert_eq!(
        verify_finite(&max, &[0; 8192], wide.as_bytes()),
        Err(Error::ResourceLimit)
    );
    let oversized = vec![0; 16 * 1024 * 1024 + 1];
    assert_eq!(
        verify_finite(&max, &[0; 8192], &oversized),
        Err(Error::ResourceLimit)
    );
    let mut rows = String::new();
    for id in 5..5 + 16384 {
        rows.push_str(&format!("{id} 2 0 2 0\n"));
    }
    let at_limit = rows.rfind("16388 ").unwrap();
    let last = format!("{}16388 0 1 4 0\n", &rows[..at_limit]);
    assert_eq!(verify_finite(&max, &[0; 8192], last.as_bytes()), Ok(()));
    rows.push_str("16389 0 1 4 0\n");
    assert_eq!(
        verify_finite(&max, &[0; 8192], rows.as_bytes()),
        Err(Error::ResourceLimit)
    );
}

fn plan(words: &[u16]) -> Vec<u8> {
    let mut out = b"OS01".to_vec();
    for w in words {
        out.extend(w.to_le_bytes());
    }
    out
}

const XOR_ZERO: &[(u16, u16)] = &[(3, 3), (3, 4), (5, 5), (6, 1), (6, 7), (1, 7), (8, 9)];
const PROOF: &[u8] = b"26 3 0 1 6 11 15 18 23 25 0\n27 -3 0 1 5 7 11 15 18 23 25 0\n28 0 26 27 0\n";

#[test]
fn reuse_a_rule_and_preserve_all_retained_wires() {
    let gates = [(3, 3), (5, 3), (6, 6), (4, 4), (8, 4), (9, 9), (7, 10)];
    let before = circuit(2, &gates, 11, 10);
    let after = circuit(2, &[(1, 1)], 5, 1);
    let rule = circuit(1, XOR_ZERO, 2, 10);
    let words = [0, 0, 1, 0, 0, 1, 5, 7, 3, 5, 6, 7, 10, 4, 8, 9, 10];
    let data = plan(&words);
    let map = verify_substitution(&before, &after, &rule, &[0], PROOF, &data).unwrap();
    assert_eq!(
        (0..=12)
            .map(|w| map.image(w).unwrap_or(0))
            .collect::<Vec<_>>(),
        [0, 1, 2, 3, 4, 0, 0, 1, 0, 0, 1, 5, 0]
    );
    assert_eq!(map.image(u16::MAX), None);

    let valid = |src: &[u8], dst: &[u8], p: &[u8]| {
        verify_substitution(src, dst, &rule, &[1], PROOF, p).is_ok()
    };
    for i in 0..data.len() {
        assert!(!valid(&before, &after, &data[..i]));
        let mut damaged = data.clone();
        damaged[i] ^= 1;
        assert!(!valid(&before, &after, &damaged), "plan byte {i}");
    }
    let mut duplicate = data.clone();
    duplicate.extend(&data[data.len() - 10..]);
    assert!(!valid(&before, &after, &duplicate));
    let mut wrong = gates;
    wrong[0] = (3, 4); // x and y happen to agree for the witness only.
    assert!(!valid(&circuit(2, &wrong, 11, 10), &after, &data));
    for dst in [
        circuit(2, &[(1, 1)], 2, 1),
        circuit(2, &[(1, 1)], 5, 3),
        circuit(2, &[(1, 4)], 5, 1),
        circuit(2, &[(1, 1), (6, 6)], 5, 1),
        circuit(3, &[(1, 1)], 5, 1),
    ] {
        assert!(!valid(&before, &dst, &data));
    }
    let mut deleted = words;
    deleted[2] = 0;
    assert!(!valid(&before, &after, &plan(&deleted)));
    let mut cyclic = gates.to_vec();
    cyclic.push((12, 1));
    let mut extra = words.to_vec();
    extra.insert(7, 0);
    assert!(!valid(&circuit(2, &cyclic, 11, 10), &after, &plan(&extra)));
}

#[test]
fn reject_a_valid_proof_of_a_different_claim() {
    let before = circuit(1, &XOR_ZERO[..3], 2, 6);
    let after = circuit(1, &[], 2, 1);
    let data = plan(&[0, 0, 1, 6, 3, 4, 5, 6]);
    let rule = circuit(1, XOR_ZERO, 2, 10);
    let restricted = circuit(1, XOR_ZERO, 3, 10);
    let fake = circuit(1, XOR_ZERO, 2, 1);
    for (c, p) in [(&restricted, PROOF), (&fake, &b"26 0 1 25 0\n"[..])] {
        assert!(verify_finite(c, &[1], p).is_ok());
        assert!(verify_substitution(&before, &after, c, &[1], p, &data).is_err());
    }
    let mut swapped = XOR_ZERO.to_vec();
    swapped[6] = (9, 8);
    let suffix = circuit(1, &swapped, 2, 10);
    assert!(verify_finite(&suffix, &[0], PROOF).is_ok());
    assert!(verify_substitution(&before, &after, &suffix, &[0], PROOF, &data).is_err());
    assert!(verify_substitution(&before, &after, &rule, &[2], PROOF, &data).is_err());
    assert!(verify_substitution(
        &before,
        &after,
        &rule,
        &[0],
        &PROOF[..PROOF.len() - 1],
        &data
    )
    .is_err());
    let huge = vec![0; 16 * 1024 * 1024 + 1];
    assert!(matches!(
        verify_substitution(&before, &after, &rule, &[0], PROOF, &huge),
        Err(Error::ResourceLimit)
    ));
}

#[test]
fn right_hand_gate_uses_the_mapped_input() {
    // NAND(x,x) = NAND(x,true). The second site uses the first output.
    let rule = circuit(1, &[(3, 3), (3, 2), (4, 5), (4, 6), (5, 6), (7, 8)], 2, 9);
    let proof = b"23 3 0 3 6 11 13 16 20 22 0\n24 -3 0 5 2 8 12 15 20 22 0\n25 0 23 24 0\n";
    let before = circuit(1, &[(3, 3), (4, 4)], 2, 5);
    let after = circuit(1, &[(2, 2), (2, 3), (5, 2)], 2, 6);
    let data = plan(&[5, 6, 4, 3, 4, 5, 5, 4, 5, 6]);
    let result = verify_substitution(&before, &after, &rule, &[1], proof, &data).unwrap();
    assert_eq!(result.image(4), Some(5));
    let stale = circuit(1, &[(2, 2), (2, 3), (4, 2)], 2, 6);
    assert!(verify_substitution(&before, &stale, &rule, &[1], proof, &data).is_err());
}
