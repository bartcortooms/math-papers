# What the Lean statements say

This note was written by an AI system to help a human check that the Lean statements say what the paper claims. It has not been checked by a specialist. The statement files are short, import only mathlib (directly or through each other), and contain no proofs; read them alongside this note.

Statement files: `ExpectedHierarchy.lean` (60 lines, basic definitions and the recurrence), `ExpectedDegrees.lean`, `ExpectedBoolean.lean`, `ExpectedAck.lean` (37 lines) and `ExpectedNear.lean` (35 lines), with `ExpectedQuadratic.lean` for degree two. The proofs end in `Hierarchy.ack_upper`, `Hierarchy.ack_lower`, `Hierarchy.endpoint_lower`, `Hierarchy.near_ack`, `Hierarchy.near_primitive`, `Hierarchy.no_primitive_budget` and `Chow.Q.robust`.

## Definitions

| Lean | Meaning | Standard notion |
|---|---|---|
| `Cube ι := ι → Bool`, `bit` | A point of the cube; `bit` sends `true` to 1 and `false` to −1. | `{−1,1}^n`. |
| `chi S x` | The product of the signs of `x` on `S`. | The character (monomial) `χ_S`. |
| `avg f` | The sum of `f` over the cube divided by its size. | Expectation under the uniform measure. |
| `moment f S` | `avg (f · chi S)`. | The Fourier coefficient of `f` at `S`. |
| `chowSq d f` | The sum of `moment f S` squared over all `S` of size at most `d`, the empty set included. | The squared Euclidean norm of the degree-`d` Chow vector. |
| `AtMost d p` | `p` is a finite linear combination of `chi S` with `|S| ≤ d`. | A polynomial of degree at most `d`. |
| `Homogeneous d p` | The same with `|S| = d`. | A homogeneous multilinear polynomial of degree `d`. |
| `label p x` | −1 if `p x < 0`, else 1. | `sgn p`, with `sgn 0 = 1`. |
| `ack` | mathlib's `ack`: `ack 0 n = n+1`, `ack (m+1) 0 = ack m 1`, `ack (m+1) (n+1) = ack m (ack (m+1) n)`. | The two-argument Ackermann function. |
| `Primrec F` | mathlib's predicate. | `F` is primitive recursive. |

## The theorems

Write `D = label p − g`.

- **Upper bound** (`AckUpperFrom d₀ c`, proved for `(3,9)`, `(4,8)`, `(5,7)`): for every `d ≥ d₀`, every `L`, every finite cube, every `p` with `AtMost d p` and every `g` with `|g| ≤ 1`: if `avg |D| ≥ 2^-L` then `chowSq d D ≥ (2^-ack (d+1) (L+c))²`.
- **Lower bound** (`AckLower`, through `BooleanExample d L N`): there exist a finite cube, a homogeneous `p` of degree `d` and a `g` with `|g| = 1` such that `avg |D| ≥ 2^-L` and `chowSq d D ≤ (2^-N)²`. Proved with `N = ack (d+1) (L−65537)` for `d ≥ 3`, `L ≥ 65538`, and with `N = ack (d+1) (L−2)` for `d ≥ 28·65539`, `L ≥ 3`. `EndpointLower` gives `N = ack (d+1) L` for `d ≥ 28·65539` and all `L`.
- **Primitive recursive budgets** (`NoPrimitiveBudget`): for every primitive recursive `F` there is `d₀` such that for all `d ≥ d₀`, `BooleanExample d 3 (F d + 1)` holds.
- **Near-complements** (`NearExample d s N`, `NearPrimitive`): as `BooleanExample`, but with `avg |D| ≥ 2(1 − 2^-s)`, that is, disagreement probability at least `1 − 2^-s`. Proved with `s = d/30` (rounded down) and `N = F d + 1`.

## Points a reader should check

- **Distance.** `avg |D|` is the `L¹` distance. For Boolean `g` it is twice the probability of disagreement.
- **Squared norms.** Lean compares `chowSq` with a squared power of two, so the bounds are on the Euclidean norm itself.
- **All dimensions.** Upper bounds quantify over every finite cube; lower bounds assert existence of some finite cube. The quantity bounded is therefore the infimum over all dimensions.
- **Competitor.** In upper bounds `g` is any function with values in `[−1,1]`. In lower bounds `g` is Boolean but need not be a threshold function.
- **Subtraction on naturals.** `L − 65537` is truncated subtraction, harmless under the stated hypothesis `L ≥ 65538`.
- **Not in Lean.** The asymptotic forms, and the items listed in the paper's proof record.
