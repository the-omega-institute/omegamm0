# Verification boundary

The [roadmap](https://github.com/the-omega-institute/omegamm0/issues/8)
requires zero axioms across all three repositories. The original proposal
to include induction and first-order axioms has been withdrawn.
[Genesis](genesis.mm0) describes operations by definitions. Under the
[calculation contract](GENESIS_CONTRACT.md) every theorem converts a
hypothesis. There is no first unconditional proof. No hypothesis in an
input file becomes available in another declaration.

## Producer and consumer responsibilities

| Owner | Input and operation | Evidence required |
| --- | --- | --- |
| omegamm0 | Embed the human-reviewed prefix in the Rust binary. Compare the submitted prefix, spec and MMB. | An independently checked conditional conversion or a rejection. Human merge and freeze are pending. |
| [omegalang](https://github.com/the-omega-institute/omegalang) | Lower a source program once to typed SSA. Feed the same nodes to a reference interpreter, checked Rust and the MM1 trace emitter. | Check concrete preconditions and arithmetic bounds, compare executions, supply explicit assumptions for each conversion. |
| [omegammX](https://github.com/the-omega-institute/omegammX) | Pin inputs, combine packages at source level, retain trace inputs and publish a single spec and proof with theorem signatures. | Reproduce the trace, independently check both files with Rust and C, and compare historical signatures. |

A failed guard may select a different register transition. To audit that
choice the consumer needs the original rule order, state, each guard and
the resulting state. A true conversion of an unrelated expression would
pass the kernel. Even a matching `_witness` and `_sound` pair only
identifies two statements. The compiler and package checks remain responsible
for connecting the recorded operations to the source and inputs. A differential
sample detects disagreement on that sample. No sample implies a universal result.

## Reproduction

Run `sh verify.sh` at the repository root. The original certificate is checked
under its own draft. The same pinned tools regenerate the stripped
[fixture](../tests/poison_pills/smoke.mmb) from [MM1](../tests/smoke.mm1)
with warnings fatal. Byte comparison guards the binary input consumed by
the Rust mutation tests. Both validators check the pair. The Rust test
writes four families of 2,500 invalid references into a temporary directory.
The C stage requires an ordinary rejection on every file. An unavailable
checker or a crash fails the build. This costs about 11 MB of mutation data
plus filesystem overhead and 10,000 C invocations. Temporary data expires
with the build. Truncation, altered bits, unpaired names, hidden axioms and
extra hypotheses have separate focused cases.

An installed CLI accepts a complete triple. It prints SHA-256 digests after
success. A release consumer must obtain the approved binary and digest
independently of the submitting compiler. No digest is frozen by this draft.

```sh
omegamm0-cli verify --genesis spec/genesis.mm0 --target tests/smoke.mm0 \
  --proof tests/poison_pills/smoke.mmb --require-witness
```

| Exit | Meaning |
| --- | --- |
| 0 | Accepted under this build's embedded prefix |
| 2 or 3 | Usage or input error |
| 9 | Root or prefix mismatch |
| 10 or 11 | Unauthorized declaration or incomplete pair |
| 12 or 13 | Invalid bytecode or syntax mismatch |
| 14 | Capacity or work limit |

## Supported subset

Only explicit prefix expressions in public declarations are supported.
After the exact genesis bytes only definitions and theorems are allowed.
A theorem has no variables and exactly one hypothesis. Use one pending
`_witness` at a time and close it with the corresponding `_sound`.
Intermediate conversions can have independent names. The reader accepts
stripped MM0B v1 output. It checks term types and unification plans against
each declaration and resolves only earlier definitions. It rejects bound
variables, local declarations, axioms, theorem applications, unfinished
proofs and unknown opcodes. A general MM0 file can be valid outside this
subset. The Rust implementation is independent of the C source.

The core uses fixed storage for 512 terms, 4,096 declaration names and
4,096 nodes per statement. Arity is limited to eight. Expression depth is
limited to 160 and each execution or unification stack to 4,096 items.
For certificates up to 32 KiB the verifier first uses 64 term slots and
512 names, nodes and stack entries. A resource limit triggers one fresh
attempt with the full workspace. Other errors are final. The unification
budget per attempt is 64 times the binary byte count.
The CLI reads files into memory. The library uses no allocator. The small
fixture benchmark times repeated full in-memory checks, counting MMB bytes
only. To include actual producer outputs in the same release measurement,
set `OMEGA_BENCH_PAIRS` to a platform search path of file stems, omitting
the `.mm0` and `.mmb` suffixes. The 200 MB/s goal remains open.
Strict Verus checks the registered core
root, including range and stack operations, decoding, progress, and the
prefix condition on success. The contracts do not establish equivalence
with every MM0 inference rule or correctness of the compiler.

## Compiler bootstrap

The [first bootstrap task](https://github.com/the-omega-institute/omegalang/issues/4)
uses a fixed seed compiler to produce Rust from an Omega arithmetic module.
The next compiler consumes that Rust in trace generation. It must regenerate
the same Rust from the same input. Compare both outputs byte for byte and
test the generated function against an independently enumerated bit table.
Identical outputs can share a bug. A separate verifier must continue to
check the resulting certificates.

Full self-hosting requires the parser, SSA construction and emitters to be
expressible in Omega and built from those sources, including their own
regeneration. A single generated arithmetic module counts as partial
bootstrapping. The Layer 0 verifier must remain buildable without running
the candidate compiler, so there is no circular prerequisite.
