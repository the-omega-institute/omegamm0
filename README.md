# OmegaMath on MM0

[简体中文](README.zh-CN.md) · [Illustrated guide in Chinese](spec/OVERVIEW.zh-CN.md) · [Milestone 0](https://github.com/the-omega-institute/omegamm0/issues/1) · [Requirements](spec/catalog.json)

Verify a binary computation, a ten-step ordered FRACTRAN run and the signed symmetries of a rational cubic lattice. The [review draft](spec/omega_core.mm0.draft) has zero axioms. Its 18 theorems are conditional conversions. A reader controls the specification. The [MM1 implementation](omega_core.mm1) supplies the proofs. No signed constitution is included.

## Three repositories

The [Chrono Harness upgrade](https://github.com/the-omega-institute/omegamm0/issues/23)
covers exactly three repositories. [omegammX](https://github.com/the-omega-institute/omegammX)
provides research packages and replays their results. [omegalang](https://github.com/the-omega-institute/omegalang)
compiles the same source into Rust and proof certificates. This repository,
[omegamm0](https://github.com/the-omega-institute/omegamm0), independently verifies
the certificates. Each repository pins its tools and runs its own checks.

## Zero-axiom verifier candidate

See the [v2 roadmap](https://github.com/the-omega-institute/omegamm0/issues/8),
[architecture](spec/ARCHITECTURE.md) and [calculation contract](spec/GENESIS_CONTRACT.md).
The proposed [genesis](spec/genesis.mm0) has no axioms. A statement such as
`add_sound` converts one explicit hypothesis. Neither that name nor a successful
conversion proves general correctness. Only a human maintainer may merge
and freeze the trust root. The existing 18 conversions keep their own draft.

## Build and verify

On Linux, run `sh verify.sh` from the checkout root. It needs sh, curl, tar, coreutils, GCC, Rust with Cargo supporting edition 2024 and network access to GitHub and crates.io. The script checks the archive digest and uses Cargo's lockfile. It compiles MM1 with warnings treated as errors. It replaces `omega_core.mmb` only after independent C verification. A nonzero exit leaves any earlier certificate unconfirmed for this run. CI keeps the certificate and draft together in the shared `chrono-unit-rust-proof-policy` artifact for one day.

For an existing certificate, `sh verify.sh --verify-only` builds just the C verifier and checks the pair. With that verifier installed, the offline verification command is `mm0-c omega_core.mmb < spec/omega_core.mm0.draft`. Pin the specification separately before trusting a result. Matching files do not establish authorship or approval.

[verify.sh](verify.sh) pins the [organization fork](https://github.com/the-omega-institute/mm0/tree/omega). The compiler includes the fixes for [partial exports](https://github.com/digama0/mm0/pull/218) and [shared unfold arguments](https://github.com/digama0/mm0/pull/219). The C sources match [upstream 0d414c0](https://github.com/digama0/mm0/tree/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0-c). Reconsider the pin when both fixes land upstream and both reproducers and this certificate pass.

## Reading the proof

The [MM0 inference rules](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0.md#verification) provide no first closed proof without a hypothesis or axiom. Each theorem starts with a hypothesis describing an expected observation. MM0 checks that unfolding the calculation gives that observation. Changing a bit on just one side breaks conversion. The empty interpretation of provability remains possible. The certificate verifies the specified conversions. The reader still checks the intended meaning of the encoding and the choice of inputs.

* **Binary arithmetic, six conversions.** Read bits from the outside in, least significant first. `b0 n` means twice n, `b1 n` means twice n plus one. In `a110` the operands are one and one and the incoming carry is zero. That cell writes zero and takes the high suffix with carry. The unused suffix is `dead`. The sixteen cells cover addition and subtraction. Subtract x from y to decide x <= y. A final `deficit` means the guard fails. The MM1 `arithmetic` macro specializes constants one bit at a time within tool limits. Check the cell names and carry links in each statement. Cases include (2^100 - 1) + 1, 8 - 1, equality and underflow.
* **FRACTRAN, one trace.** [OmegaMath's Step](https://github.com/the-omega-institute/omegamath/blob/2fa25f5ccbfbe3297bab86362421975c0f83e365/src/OmegaMath/Computability/Fractran.lean) tests the stored denominator before multiplying. The MM1 interpreter scans the rule list in order. A deficit advances to the tail and records a failed index. A hit applies state - denominator + numerator and restarts at the head. Slots hold exponents of 2, 3 and 5, each from 0 to 15. For [5/2, 5/3], both rules initially match. The first step must produce [3,6,1], not [4,5,1]. Four hits on the first rule and six on the second take [4,6,0] to [0,0,10]. Two failed guards witness the final halt. The draft fixes the entire schedule and its bit operations. General interpreter determinism and prime factorization remain outside these theorems.
* **Geometry, eleven conversions.** [OctantEdgeSum](https://github.com/the-omega-institute/omegamath/blob/2fa25f5ccbfbe3297bab86362421975c0f83e365/src/OmegaMath/Geometry/OctantEdgeSum.lean) motivates the axis exchange. This extension uses triples of signed binary numerators over one fixed positive binary denominator d. For each numerator x, instantiate X with its opposite. Two adjacent swaps permute the six ordered axes and three flips permute the eight sign choices. These generators suffice because every permutation is a product of adjacent swaps and every sign pattern a product of flips. The last six statements check all 48 images of each signed unit displacement. In the chosen nearest-neighbor graph every edge has length 1/d, so this is the least positive path length. The reasoning from generators to closure and from edges to graph distance is external. There is no claim about a continuous sphere.

Contributors can find the registered local and CI entry points in the [host guide](.chrono-harness/USAGE.md) and [file map](.chrono-harness/FILEMAP.json).
