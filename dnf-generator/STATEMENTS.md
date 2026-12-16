# What the Lean statements say

This note was written by an AI system to help a human check that the Lean statements say what the paper claims. It has not been checked by a specialist. The statement files are short, import only mathlib (directly or through each other), and contain no proofs; read them alongside this note.

Statement files: `ExpectedSeed.lean` (33 lines) and `ExpectedTenth.lean` (28 lines) state the generator at error 1/10; `ExpectedBias.lean`, `ExpectedSampler.lean` and `ExpectedGenerator.lean` state the small-bias theorems behind it. The proofs end in `SmallBias.binarySeed`, `SmallBias.tenth`, `SmallBias.winners`, `SmallBias.dnfs` and `Sampler.full_bias`.

## The generator statement (`BinarySeed`)

| Lean | Meaning |
|---|---|
| `n`, `s` | Number of variables and number of terms. |
| `vars a`, `val a` | Term `a` is the AND of the literals "`x i = val a i`" for `i` in `vars a`. Any signs, any widths. |
| `event x` | Some term is satisfied by `x`: the DNF accepts. |
| `K`, `e` | A finite field of characteristic two and a bijection between `b`-bit strings and `K` that turns XOR into addition. |
| `bits u v i` | The output bit for variable `i`: the negation of coordinate `j` of `v · u^i`, for a fixed coordinate `j`. |
| `halfSeed n s` | An explicit natural number of order `log n + log s · (log log s)³`. |

The statement: if `b ≥ halfSeed n s`, then for every such field, bijection, coordinate and DNF, the fraction of seed pairs `(u, v)` whose output satisfies the DNF differs from the fraction of all inputs that satisfy it by at most 1/10. The seed is `2b` bits.

## Points a reader should check

- **The class fooled** is every DNF with `s` terms on `n` variables. CNFs follow by complement, argued in the paper.
- **The field is a hypothesis.** Lean assumes a field with `2^b` elements and an XOR-linear identification. That such a field exists and can be constructed in polynomial time is standard and is argued in the paper.
- **Seed length.** `halfSeed` is explicit. That it is `O(log n (log log n)³)` when `s` is polynomial in `n` is a calculation in the paper.
- **Error.** Fixed at 1/10. The dependence on the error is in the small-bias statements.
