# Math papers

Papers by Bart Cortooms (ORCID 0009-0008-6990-7790) with their LaTeX sources and Lean 4 formalizations. The proofs, formalizations and text were produced primarily by AI systems under the author's direction. None of the papers has been peer reviewed, and no claim of priority has been externally confirmed.

Each directory is a Lake project pinned to Lean 4.28.0 and mathlib v4.28.0, except `heat-smoothing`, whose Lean proof is in [heat-smoothing-lean](https://github.com/bartcortooms/heat-smoothing-lean) on Lean 4.37.0.

## Where to start

Three results are the main ones.

- **[Almost linear heat smoothing on the Hamming cube](heat-smoothing)** ([PDF](heat-smoothing/heat.pdf), [Lean proof](https://github.com/bartcortooms/heat-smoothing-lean)). For a function on the cube with no Fourier terms below degree `d` and every `2 ≤ p < ∞`, the heat semigroup contracts it in `L^p` at rate `((p−1)/(256p²)) · d / (1 + ⌊log₂ d⌋)²` with constant one in front. This is the heat smoothing conjecture of Mendel and Naor for `p ≥ 2` up to the squared logarithm; earlier rates were powers of `d` below one. The theorem, including Hilbert-valued functions, is checked in Lean 4.37, and a mathlib-only challenge file is accepted by `lake comparator` with three kernels. The paper also shows the rate cannot exceed `(2/p + o(1)) d`.
- **[Near-optimal bounded independence for constant-depth circuits](near-optimal-independence)** ([PDF](near-optimal-independence/independence.pdf), [what the Lean statements say](near-optimal-independence/STATEMENTS.md)). For fixed depth `d`, independence of order `log^(d-1)(m) · [(log log m)² + log(1/ε)]` fools circuits with `m` gates. The best earlier exponent we found was `3d + O(1)` (Tal, 2017); the lower bound is `log^(d-1)(m) · log(1/ε)`.
- **[Ackermann bounds for the Chow parameters of polynomial thresholds](chow-all-degrees)** ([PDF](chow-all-degrees/chow-degrees.pdf), [what the Lean statements say](chow-all-degrees/STATEMENTS.md)). Matching upper and lower bounds, on the same row of the Ackermann function, for how closely the low-degree Fourier coefficients of a bounded function can match those of a far-away degree-`d` threshold function. Diakonikolas and Kane, who proved an upper bound of this type, stated that they believed the truth was quasi-polynomial.

Two further results answer questions that others have recorded as open: the [short seed for DNFs](dnf-generator) ([statements](dnf-generator/STATEMENTS.md)) and the [Bernstein–Markov inequality on the cube](cube-bernstein) ([statements](cube-bernstein/STATEMENTS.md)). The remaining papers are earlier or supporting work.

In each project the files named `Expected*.lean` state the main theorems using only mathlib and a few short definitions, separately from the proofs. The `STATEMENTS.md` notes map those definitions to the standard ones and list what is not covered by Lean. The notes were written by an AI system as an aid; no specialist has audited the statements.

## Status

| Directory | Paper | Main result | Checked in Lean | Written proof only |
|---|---|---|---|---|
| [`heat-smoothing`](heat-smoothing) | *Almost linear heat smoothing on the Hamming cube for exponents at least two* ([PDF](heat-smoothing/heat.pdf)) | For `d`-tails on the cube and `2 ≤ p < ∞`: `‖e^{-tD}f‖_p ≤ exp(−λt)‖f‖_p` and `‖Df‖_p ≥ λ‖f‖_p` with `λ = ((p−1)/(256p²)) d/(1+⌊log₂ d⌋)²`. Upper bound `(2/p + o(1)) d` on any such rate. | `mathlibHeatBound`, `standardHeatBound`, `HeatCube.energyBound`, `heatBound`, `pairingBound`, `generatorBound`, `hilbertHeatBound`, `hilbertGeneratorBound` (57 modules, in [heat-smoothing-lean](https://github.com/bartcortooms/heat-smoothing-lean)) | The second proof by the maximum principle; the upper bound on the rate. |
| [`decision-lists`](decision-lists) | *Bounded independence for decision lists and DNFs* ([PDF](decision-lists/decision-lists.pdf)) | Independence of order `w log² w` fools the first satisfied rule of a width-`w` decision list. Order `log s (log log s)²` fools `s`-term DNFs at constant error. | `DLCheck.listResult` (main estimate) and `DLCheck.dnfResult` (error at most 1/8 for every `s`-term DNF at an explicit order). Statements in `ExpectedDL.lean`. | Small-error corollary (uses a theorem of Tal), lower-bound example, certificate applications. |
| [`near-optimal-independence`](near-optimal-independence) | *Near-optimal bounded independence for constant-depth circuits* ([PDF](near-optimal-independence/independence.pdf)) | For fixed depth `d`, independence of order `log^(d-1)(m) · [(log log m)² + log(1/ε)]` fools depth-`d` circuits with `m` gates to error `ε`. At fixed error this is within `(log log m)²` of the parity lower bound, and for every fixed depth it gives a bound of the form asked for in Open Problem 2.4 of Hatami and Hoza's survey. Also holds under small bias. | `AC.all_errors`: the theorem for exactly matching distributions at every error `2^-l`, with independence of order `h^(d-1) · [(1 + log h)² + l]` for depth `d` and at most `2^h` gates, and no analytic hypotheses (statement in `ExpectedCircuit.lean`, `ExpectedRate.lean`, `ExpectedGain.lean` and `ExpectedFull.lean`). `AC.bounded_independence`: an earlier fixed-error form. `Witness.simultaneous`: the key lemma (statement in `ExpectedWitness.lean`). | The small-bias version, the paper's explicit constants, the inclusion of ordinary circuits in the unrolled class used in Lean, and the asymptotic forms. |
| [`constant-depth`](constant-depth) | *Bounded independence for constant-depth circuits via a single Fourier layer* ([PDF](constant-depth/boundary.pdf)) | Independence of order `log^(d-1)(m) log(m/ε)` fools depth-`d` circuits with `m` gates. | `Boundary.transfer`: the finite transfer theorem (Theorem 3), with the bound on one Fourier layer as an explicit hypothesis. Statement in `ExpectedAC.lean`. | Application of Tal's Fourier tail bound, path count, unequal biases, sandwiching polynomials, lower bound. |
| [`dnf-generator`](dnf-generator) | *A short seed for DNFs and CNFs from small-bias distributions* ([PDF](dnf-generator/generator.pdf)) | Small-bias distributions fool width-`w` decision lists at log inverse bias `O(w log³ w)`. This gives an explicit generator for polynomial-size DNFs and CNFs with error 1/10 and seed length `O(log n (log log n)³)`, the target of Open Problem 5.2 in Hatami and Hoza's survey. | `SmallBias.winners`, `SmallBias.dnfs` (the small-bias theorems), `Sampler.full_bias`, and `SmallBias.tenth`, `SmallBias.binarySeed` (error at most 1/10 for every `s`-term DNF from two field elements or two bit strings). Statements in the five `Expected*.lean` files. | Polynomial-time construction of the fields, CNF and padding reductions, the asymptotic seed length, the second proof variant and the sandwiching polynomials. |
| [`robust-chow`](robust-chow) | *Sharp robustness of Chow parameters* ([PDF](robust-chow/robust-chow.pdf)) | If a halfspace and a bounded function are at distance `ε`, their Chow parameters differ by at least `ε^O(log log(1/ε))`, which is the optimal order. Every halfspace is `ε`-close to one with integer weights of norm `√n · (1/ε)^O(log log(1/ε))`. | `Chow.main` (robustness), `Chow.lower` (matching lower bound for bounded competitors), `Chow.integer_approximation`. Statements in `ExpectedChow.lean` and `ExpectedConsequences.lean`. | Asymptotic forms, Boolean competitors, the joint lower bound on integer weights, the algorithmic consequence. |
| [`chow-degree-two`](chow-degree-two) | *The precision of Chow parameters beyond degree one* ([PDF](chow-degree-two/chow-hierarchy.pdf)) | For degree-two threshold functions, the Chow distance forced by `L¹` distance `2^-L` can be as small as `2^-B` with `log B = L log L + L log log L + O(L)`, and no smaller. A quasi-polynomial tolerance, which Diakonikolas and Kane stated they believed sufficient, therefore fails already at degree two. Lower-bound constructions at every degree. | `Chow.Q.robust` (the finite upper bound on precision, statement in `ExpectedQuadratic.lean`) and `Hierarchy.quadratic`, `Hierarchy.no_quasipolynomial`, `Hierarchy.all_degrees` (the constructions, statements in `ExpectedHierarchy.lean`). | The asymptotic comparison of the two finite bounds, Boolean competitors, the reconstruction consequence, and the upper-bound proof as written in the paper (Lean follows a different route). |
| [`chow-all-degrees`](chow-all-degrees) | *Ackermann bounds for the Chow parameters of polynomial thresholds* ([PDF](chow-all-degrees/chow-degrees.pdf)) | For threshold functions of degree `d ≥ 3`, the Chow distance forced by `L¹` distance `2^-L` is `2^-B` with `A(d+1, L−65537) ≤ B ≤ A(d+1, L+9)`, where `A` is the Ackermann function; for very large `d` the bounds are `A(d+1, L)` and `A(d+1, L+7)`. The Ackermann-type bound of Diakonikolas and Kane is therefore essentially tight at every degree from three on. For every primitive recursive `F` and all large `d`, a degree-`d` threshold and a Boolean function can disagree on all but a `2^(-d/30)` fraction of inputs while their Chow vectors agree to within `2^-F(d)`. Includes the degree-two result. | `Hierarchy.ack_upper`, `Hierarchy.ack_lower`, `Hierarchy.endpoint_lower`, `Hierarchy.near_ack`, `Hierarchy.near_primitive`, `Hierarchy.no_primitive_budget` (statements in `ExpectedAck.lean` and `ExpectedNear.lean`), with `Chow.Q.robust` and `Hierarchy.all_degrees` as in `chow-degree-two`. | The asymptotic forms, Boolean rounding in general, one clause of Theorem 4 at an explicit cutoff, the converse on agreement, the reconstruction consequence, and the upper-bound proofs as written in the paper. |
| [`cube-bernstein`](cube-bernstein) | *Bernstein–Markov inequalities on the discrete cube at even exponents* ([PDF](cube-bernstein/bernstein.pdf)) | For functions of degree at most `d` on a product of finite probability spaces, `‖Df‖_p ≤ 16 m d ‖f‖_p` when `p = 2m` with `m` odd, and `O(m d log(md))` when `m` is even. | `CubeBernstein.bernstein`: the case `m` odd for complex functions on the uniform Boolean cube. Statement in `ExpectedCube.lean`. | General product spaces, `m` even, Hilbert-space values, powers and heat flow, gradients. |
| [`binary-span`](binary-span) | *Limited independence and a square-root lower bound for monotone real circuits* ([PDF](binary-span/paper.pdf)) | Monotone real circuits for an explicit binary span function need size `2^Ω(√N)`. | `SharpSpan.Joint.circuit`, `.combined`, and the hitting and sunflower theorems. Statements restated with mathlib definitions only in `ExpectedSpan.lean`, linked in `SpanLink.lean`. | Computability of the matrices, the samplers, proof-complexity theorems, multislices and real-valued leaves. |
| [`binary-span`](binary-span) | *Exponential monotone real formula size for binary span* ([PDF](binary-span/formulas.pdf)) | Monotone real formulas for binary span need exponential size. | `SharpSpan.Joint.formula` and the comparison inequality (`SpanCheck.comparisonResult`, `SpanCheck.formulaResult`). | Proof-complexity consequences and the general-arity statements. |

All ten papers are unreviewed preprints. No specialist has confirmed that any of the results is new; each paper lists the earlier work it was compared against. Every Lean declaration listed depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Checking the proofs

In a directory, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

The build prints the axioms used by the main declarations. They should be `propext`, `Classical.choice` and `Quot.sound` only.

The eight projects in this repository were built this way on 16 December 2026 with Lean 4.28.0 and mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, using a prebuilt copy of mathlib in place of `lake exe cache get`. In addition, `cube-bernstein` was built from a fresh clone exactly as described above, including the cache download, with the official Lean 4.28.0 release. If a build runs out of memory, set `LEAN_NUM_THREADS=2` to limit the number of modules compiled at once; `chow-degree-two` needed this under a 3 GB limit. Each build completed without errors or warnings and printed the three standard axioms for the declarations in the table. Earlier, the main modules were also replayed with `leanchecker`. `chow-all-degrees` was built with the same setting and peaked at 2.3 GB.

`binary-span/check.py`, `binary-span/encoder.py`, `dnf-generator/seed_check.py` and `cube-bernstein/check.py` are small finite checks. The first two need only the Python standard library.

## Building the papers

Each paper builds with pdfLaTeX. `binary-span/paper.tex` and `binary-span/formulas.tex` input `encoder.tex`, `cutting.tex` and `sparse.tex` from the same directory.

## Reporting errors and prior work

If you find a mistake in a proof, a mismatch between a paper and its Lean statement, or earlier work that already contains one of these results, please open an issue. Reports of prior work are especially welcome, since no specialist has yet checked priority.

## Citing

Cite a paper by its title, the author, the year 2026 and this repository's URL, and give the commit hash you read. For example:

> B. Cortooms. *Bounded independence for decision lists and DNFs.* Manuscript, 2026. https://github.com/bartcortooms/math-papers (commit `<hash>`).

## Licence

Copyright 2026 Bart Cortooms.

* **Papers** (the `.tex` and `.pdf` files): [Creative Commons Attribution 4.0 International](LICENSE-CC-BY). You may share and adapt them, provided you give credit.
* **Code** (the Lean sources, the Lake configuration files and the Python scripts): [Apache License 2.0](LICENSE-APACHE).
