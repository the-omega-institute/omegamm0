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
| omegamm0 | Embed the human-reviewed prefix in the Rust binary. Compare the submitted prefix, spec and MMB. | An independently checked conditional conversion or a rejection. Maintainers froze the trust root at [v1.0.0](https://github.com/the-omega-institute/omegamm0/tree/v1.0.0). |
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
For certificates up to 2 KiB the verifier starts with 32 term slots and
64 names, nodes and entries per stack. Above 2 KiB through 32 KiB it starts
with 64 term slots and 512 entries per other table. Both sizes run the
same checker. A resource limit triggers one fresh attempt from the original
bytes with the full workspace. Other errors are final. Larger certificates
use the full workspace directly. The unification budget per attempt is
64 times the binary byte count.

Declaration names share a 4,096-bucket index. Each bucket points to its
newest declaration and each declaration links to the previous one in that
bucket. The verifier compares the full names on this chain. Zero ends the
chain. Verus checks that the links skip no matching name and strictly
decrease. The index uses 8,320, 9,216 and 16,384 bytes respectively
in the three workspaces. Collisions can still put every name in a
single bucket, so the declaration count remains bounded.

A verification attempt keeps up to 64 successful theorem conversions.
A candidate is selected by proof length and up to 16 unifier bytes.
The checker still validates the declaration header and the fresh name.
Reuse requires identical unifier bytes, proof instructions, and statement
text after the colon through the semicolon. The append-only term table
must have the same length. Theorems cannot reference earlier proofs.
A mismatch runs the full check. A match charges the original unification
cost. Entries borrow the input slices and are discarded at the end of
each attempt, including on a retry with the larger workspace.

Four additional slots retain checked definitions within the same attempt.
A hit requires the same argument count, argument and result sorts, unifier,
instructions and exact text after the name through the semicolon.
Term indices only grow and earlier references keep their meaning.
The checker rejects duplicate names and checks each parameter against
every name added since the last match, including the current name.
It charges the original cost and appends a distinct signature for the
new name. Any mismatch takes the ordinary parsing and execution path.

The CLI reads files into memory. The library uses no allocator. The small
fixture benchmark times repeated full in-memory checks, counting MMB bytes
only. To include actual producer outputs in the same release measurement,
set `OMEGA_BENCH_PAIRS` to a platform search path of file stems, omitting
the `.mm0` and `.mmb` suffixes. The [200 MB/s measurements](https://github.com/the-omega-institute/omegamm0/issues/10)
are specific to the recorded inputs, host and run.
Strict Verus checks the registered core
root, including range and stack operations, decoding, progress, and the
prefix condition on success. The contracts do not establish equivalence
with every MM0 inference rule or correctness of the compiler.

## Finite input claims

Run `omegamm0-cli finite --circuit F.ocirc --witness F.witness --lrat F.lrat`
without a compiler or solver. The checker first runs one input that must
satisfy the filter and clear the failure bit. It then checks that no input
can satisfy the filter and set the failure bit. For example, with filter
true and failure equal to the input bit, zero passes the first check but
one is a counterexample. The second check rejects that claim.

The caller must identify the expected circuit independently. Replacing
the failure bit with a constant zero can produce a valid certificate for
a different claim. This check does not prove the translation from Omega
source to circuit, or equivalence to generated Rust. The existing MM0
conversion checker runs separately.

* OC01 starts with the four ASCII bytes `OC01`, followed by four little
  endian u16 fields for input count, gate count, filter wire and failure
  wire. Wire 1 is false and wire 2 is true. One or more input bits follow,
  then one wire per NAND gate. Each gate encodes two earlier wire numbers
  as little endian u16 values. The last wire cannot exceed 65,535.
  Pack the witness in input order, low bit first, with zero padding.
* The verifier reconstructs clauses in order. Start with units (-1) and
  (2). For each z = NAND(a,b), add (a z), (b z) and (-a -b -z).
  When a equals b the last clause is (-a -z). Append filter and failure
  as positive units. The first clause has ID 1.
* Accept only the positive-hint RUP subset of ASCII LRAT. Each line is
  `id literals... 0 hints... 0` followed by LF, with single spaces,
  canonical decimal numbers and consecutive IDs. Negate the proposed
  clause. Each earlier clause named as a hint must force exactly one
  assignment until the final hint contradicts the assignments. Only a
  checked empty clause at end of file completes the proof. No deletion,
  RAT or binary records are supported. Limits are 16 MiB of proof data,
  16,384 additions and 128 distinct variables per learned clause.

Verus checks bounds, progress and the contracts in the core, including
the NAND truth function. Soundness of the full proof checker remains
a separate review obligation.

## Reusing an equivalence

```sh
omegamm0-cli substitute --before original.ocirc --after reduced.ocirc \
  --map changes.osub --lemma rule --sha256 "$expected_rule_digest"
```

Supply the expected lowercase SHA-256 of `rule.ocirc` independently. The
CLI checks it and passes the circuit, `rule.witness` and `rule.lrat` to the
core. A digest alone cannot prove the rule. The core checks the proof once
per plan with filter wire 2 (true). For example, XOR(x,x) may become false.
XOR(x,y) also evaluates to false at (0,0), but the old wiring fails the
repeated-input check.

The last four NAND gates of the rule must compute XOR in this exact
order, with failure wire p+3.

```text
p = NAND(L,R)    p+1 = NAND(L,p)    p+2 = NAND(R,p)    p+3 = NAND(p+1,p+2)
```

The left template spans the first gate through L. The right template
either returns a constant or input directly (p=L+1), or spans L+1 through
R=p-1. It may use only constants, inputs and earlier right gates.

The plan starts with ASCII `OS01`. Remaining fields are little endian u16.
The entire file fits in 16 MiB.

* One entry per original gate, in order, gives the destination wire or
  zero for a dropped gate. Constants and inputs keep their IDs.
* One or more records follow in strictly increasing original root order.
  Each gives the original root and one binding per rule wire 3 through
  p-1. Inputs bind to earlier retained original wires. Left gates bind to
  original gates through that root. Right gates bind to destination gates.
  Their inputs use the verified images of the original bindings.
* Each site must match both templates and the mapped result. Every other
  retained gate must still compute NAND of its two mapped operands.
  Operand order may swap. Both graphs must be well formed, including
  unused gates, and preserve the input count, filter and failure outputs.

Callers of `verify_substitution` must require a `WireMap::image` for each
additional exported wire and compare it with the claimed new ID. Bind
the original circuit and exports to the intended program independently.
The CLI checks the two public circuit outputs only. Use `finite` for
the actual property of the resulting circuit.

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
