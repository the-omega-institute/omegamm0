# Zero-axiom L0 contract

[genesis.mm0](genesis.mm0) is the proposed byte prefix for verification.
It contains three sorts, eight primitive terms and sixteen explicit
definitions. It has no axioms or inference rules. Only the human maintainer
can merge and freeze a release. The MM1 producer supplies the proof file.
A verifier must compare it against a specification with the exact prefix.

## Syntax and interpretation

Only `wff` is provable. `claim` wraps a `nat` expression as a formula.
The symbols carry no built-in arithmetic meaning. We use `n0` for zero
and read `b0 n` and `b1 n` as twice n and twice n plus one. Outermost
bits are least significant. Leading zeroes are syntactically significant.
`vnil` and `vcons` describe finite lists. There is no induction principle.

Each cell name embeds three bits i, j, k. In a cell `aijk`, set t = i + j + k.
In a cell `sijk`, set t = i - j - k. The low bit is t modulo 2.
The two arguments supply high suffixes for outgoing carry or borrow 0 and 1.
Addition selects the second suffix if t >= 2. Subtraction selects it if t < 0.
The definition prepends the low bit to the selected suffix. For example,
`a110` selects the second suffix and prepends zero. These are the sixteen
definitions to audit. The unselected suffix may be `dead`. A terminal
outstanding borrow may be marked `deficit`. Neither marker denotes a number.

## What the certificate establishes

The [smoke specification](../tests/smoke.mm0) and [MM1 source](../tests/smoke.mm1)
repeat the exact prefix. Each theorem takes one hypothesis of the form
`claim expected` and returns `claim expression`. The MM1 proof uses the
hypothesis after definition unfolding. The C verifier checks the conversion.

| Statement | Expression | Expected syntax |
| --- | --- | --- |
| `add_witness` | `a100 n0 dead` | `b1 n0` |
| `add_sound` | `a110 dead ( b1 n0 )` | `b0 ( b1 n0 )` |

Changing the expected bit in either statement must make the original
certificate fail. The names alone certify neither satisfiability nor
universal soundness. These conversions do not prove either hypothesis,
establish that a producer encoded its input correctly, or prove any
unconditional arithmetic proposition. By the upstream
[MM0 derivation rules](https://github.com/digama0/mm0/blob/0d414c0bfdaaeb7fea571895127abc1fa5a3d956/mm0.md#verification),
definitions can change the expression of an existing proof. With no axioms
or previously established closed theorems there is no first closed proof
of a formula in this system.
