# What the Lean statements say

This note was written by an AI system to help a human check that the Lean statements say what the paper claims. It has not been checked by a specialist. The statement files are short, import only mathlib (directly or through each other), and contain no proofs; read them alongside this note.

Statement file: `ExpectedCube.lean` (47 lines). The proof ends in `CubeBernstein.bernstein : CubeBernstein.Bernstein`.

## Definitions

| Lean | Meaning | Standard notion |
|---|---|---|
| `Point I := I → Bool` | A point of the cube. | `{−1,1}^n`. |
| `walsh s x` | The product over `i` in `s` of −1 if `x i` is true, else 1. | The Walsh character `w_s`. |
| `change x i` | `x` with coordinate `i` flipped. | |
| `lap f x` | The sum over `i` of `(f x − f (change x i))/2`. | The generator `Δ = Σ_i (I − E_i)`, which multiplies `w_s` by `|s|`. |
| `low d f` | `f` is a complex combination of `walsh s` with `|s| ≤ d`. | `f` has degree at most `d`. |
| `moment p f` | The sum over the cube of `|f|^p`. | `2^n · ‖f‖_p^p`. |

## The theorem

`Bernstein` says: for every finite `I`, all naturals `r` and `d`, and every complex `f` with `low d f`,

    moment (4r+2) (lap f) ≤ (16 (2r+1) d)^(4r+2) · moment (4r+2) f.

With `p = 4r+2 = 2m` and `m = 2r+1` odd, this is `‖Δf‖_p ≤ 16 m d ‖f‖_p`.

## Points a reader should check

- **Normalization.** `moment` is an unnormalized sum on both sides, so the inequality is the same as for the uniform probability measure.
- **No dependence on dimension.** The constant does not involve the size of `I`.
- **Scope.** Lean covers the uniform Boolean cube, complex values and `m` odd. General product spaces, `m` even, Hilbert-space values and the consequences are written proofs.
- **Sign of the generator.** `lap` is the positive operator; some authors write `−Δ` or `L`.
