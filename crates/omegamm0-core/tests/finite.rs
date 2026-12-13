use omegamm0_core::{verify_finite, Error};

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
