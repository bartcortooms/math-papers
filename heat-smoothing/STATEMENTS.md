# What the Lean statements say

This note was written by an AI system to help a human check that the Lean statements say what the paper claims. It has not been checked by a specialist. Read `MathlibStatement.lean` first: it is 20 lines, imports only mathlib and uses no definitions of ours.

## The headline statement

`MathlibHeatBound` (file `MathlibStatement.lean`) says: for all natural `n`, `d ≥ 1`, real `p ≥ 2`, `t ≥ 0` and every `f : (Fin n → Bool) → ℝ`, with

- `μ` the uniform probability measure on `Fin n → Bool`,
- `χ S x` the product over `i ∈ S` of `−1` if `x i` is true and `1` otherwise,
- `fHat S` the integral of `f · χ S` against `μ`,
- `heatAt x` the sum over all `S` of `exp(−t·|S|) · fHat S · χ S x`,

if `fHat S = 0` for every `S` with `|S| < d`, then

    eLpNorm heatAt p μ ≤ exp(−((p−1)/(256 p²)) · d · t / (1 + log₂ d)²) · eLpNorm f p μ,

where `eLpNorm` is mathlib's `L^p` seminorm and `log₂` is the integer part of the binary logarithm (`Nat.log 2 d`). This is the first inequality of Theorem 1 of the paper for real functions.

`StandardHeatBound` (file `StandardStatement.lean`) is the same statement with the norm written as the `p`-th root of the average of `|g|^p`. `MathlibBridge.lean` derives the first from the second.

## The other statements

These use the definitions at the top of `ExpectedHeat.lean`: `Point n` is `Fin n → Bool`; `mean` is the uniform average; `walsh S` is `χ S`; `coeff f S` is the mean of `f · walsh S`; `tail d f` says `coeff f S = 0` whenever `|S| < d`; `energy h` is the sum of `|S| · (coeff h S)²`; `heat t f` is the sum of `exp(−t|S|) · coeff f S · walsh S`; `moment p f` is the mean of `|f|^p`; `signedPower β u` is `sgn(u)|u|^β`; `rate d` is `d / (1024 (log₂ d + 1)²)`.

| Lean proposition | File | Says | In the paper |
|---|---|---|---|
| `HeatCube.EnergyBound` | `ExpectedHeat` | `rate d · moment p f ≤ energy (signedPower (p/2) ∘ f)` for real `d`-tails | the main estimate (3), with `≤` |
| `HeatCube.HeatBound` | `ExpectedHeat` | `moment p (heat t f) ≤ exp(−(4(p−1)/p) · rate d · t) · moment p f` | `p`-th power of (2) |
| `HeatCube.PairingBound` | `ExpectedGenerator` | `decay p d · moment p f ≤ mean(|f|^(p−2) · f · generator f)` | (1), real case |
| `HeatCube.GeneratorBound` | `ExpectedGenerator` | `decay p d · ‖f‖_p ≤ ‖generator f‖_p` | second part of (2) |
| `HeatCube.HilbertHeatBound`, `HilbertGeneratorBound` | `ExpectedHilbert` | the heat and generator bounds for `f` with values in any real inner product space | Theorem 1, Hilbert case |
| `HeatCube.SmallTimeBound` | `ExpectedHeat` | a time-dependent refinement | not in the paper |
| `HeatCube.Replicas.CoordinateBound`, `CoordinateHilbertBound` | `ExpectedProduct` | the same bounds, with weaker constants, for a finite product of probability spaces described by an abstract expectation with coordinate averages | not in the paper |

Here `decay p d = (p−1) d / (256 p² (log₂ d + 1)²)`, which is the paper's `λ_{p,d}`.

## Points to check

- **Complex Hilbert spaces.** The Lean statement is for real inner product spaces. A complex Hilbert space is covered through its underlying real space, as in the paper.
- **The product statements are not about mathlib product measures.** They assume the identities bundled in `Coordinates`. `Product.md` gives the paper argument that ordinary product measures satisfy them.
- **Not in Lean:** the second proof (Section 6 of the paper) and the upper bound (Section 7).

## Axioms

`BridgeAudit.lean`, `MathlibAudit.lean` and `ExtensionAudit.lean` print the axioms of every theorem above. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.
