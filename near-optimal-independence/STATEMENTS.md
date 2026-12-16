# What the Lean statements say

This note was written by an AI system to help a human check that the Lean statements say what the paper claims. It has not been checked by a specialist. The statement files are short, import only mathlib (directly or through each other), and contain no proofs; read them alongside this note.

Statement files: `ExpectedCircuit.lean` (definitions), `ExpectedRate.lean` (the fixed-error theorem and the width), `ExpectedGain.lean` and `ExpectedFull.lean` (the theorem at every error). The proofs end in `AC.bounded_independence : AC.BoundedIndependence` and `AC.all_errors : AC.AllErrors`. The key lemma is stated separately in `ExpectedWitness.lean`.

## Definitions

| Lean | Meaning | Standard notion |
|---|---|---|
| `Cube ι := ι → Bool` | An assignment to the input bits, indexed by a finite type `ι`. | A point of `{0,1}^n`. |
| `Func ι := Cube ι → ℝ` | A real function on assignments. A Boolean function takes values 0 and 1. | |
| `pattern S v` | 1 if the input agrees with `v` on every coordinate in `S`, else 0. | An AND of literals. |
| `polarity b f` | `f`, or `1 - f` if `b` is true. | Optional negation. |
| `Gate M d f` | Depth 0: the constant 1. Depth `d+1`: an AND of any number of literals and of at most `M` gates of depth `d`, each optionally negated. | An AND gate with unbounded fan-in from inputs and fan-in at most `M` from gates. OR gates arise by negating inputs and output. |
| `Circuit M d F` | `F` is a gate of depth `d`, optionally negated. | A depth-`d` circuit over AND, OR, NOT. |
| `UniformThrough P q` | For every set `S` of at most `q` coordinates and every pattern on `S`, the `P`-mass of inputs matching it is `2^-|S|`. | `P` is `q`-wise uniform (`q`-wise independent with uniform marginals). |

## The theorem

`BoundedIndependence` says: for `1 ≤ M ≤ 2^h`, `1 ≤ d`, `1 ≤ l ≤ h`, every probability mass function `P` that is uniform through `budget d h l` coordinates, and every `F` with `Circuit M (d+1) F`,

    |E_P[F] − E_uniform[F]| ≤ 2^-l.

`budget d h l` is an explicit natural number, of order `h^d (1 + log h)^2 4^l` for fixed `d`.

`AllErrors` is the stronger statement. It drops the hypothesis `l ≤ h`: for `1 ≤ M ≤ 2^h`, `1 ≤ d`, `1 ≤ h`, `1 ≤ l`, every probability mass function `P` that is uniform through `fullBudget M d h l` coordinates, and every `F` with `Circuit M (d+1) F`,

    |E_P[F] − E_uniform[F]| ≤ 2^-l.

`fullBudget` is defined in three cases. If `l ≤ h` it is `sharpBudget d h l`, of order `h^d [(1 + log h)^2 + l]` for fixed `d`. If `l > h` and `(M+1)^(d+1) ≤ l` it is `2l`. Otherwise it is `2 * highWidth (d+1) h l`, of order `h^d l`. A sufficient budget may drop at a case boundary; that is harmless.

## Points a reader should check

- **Depth convention.** The theorem is stated at Lean depth `d+1`, which is the paper's depth. A Lean depth counts layers of AND gates with free negations, so an alternating AND/OR circuit of depth `D` has Lean depth `D`.
- **Circuits are unrolled.** `Gate` is a tree: a shared gate is repeated at each use. The parameter `M` bounds the number of gate inputs of each gate, not the total size. A circuit with at most `M` gates in the usual sense unrolls into this class with the same `M` and depth; that inclusion is argued in the paper, not in Lean.
- **Range of the error.** In `BoundedIndependence` the hypothesis `l ≤ h` restricts the error to `ε ≥ 1/M`, and the dependence on the error is `4^l`, that is `1/ε²`. `AllErrors` has no restriction on `l` and its dependence on the error is linear in `l`, that is `log(1/ε)`. The small-bias version is a written proof.
- **Which hypothesis is used in the second case.** When `(M+1)^(d+1) ≤ l` the budget is `2l`, which does not depend on the circuit at all. The reason is elementary: expanding every negation writes the circuit as a signed sum of at most `2^l` conjunctions of literals, and `2l`-wise uniformity determines the mean of each conjunction up to `2^-2l`.
- **Constants.** `budget` uses the constants of the formal proof, which differ from the paper's.
