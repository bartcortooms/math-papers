# Math papers

Papers by Bart Cortooms (ORCID 0009-0008-6990-7790) with their LaTeX sources and Lean 4 formalizations. The proofs, formalizations and text were produced primarily by AI systems under the author's direction. None of the papers has been peer reviewed, and no claim of priority has been externally confirmed.

Each directory is a Lake project pinned to Lean 4.28.0 and mathlib v4.28.0.

## Status

| Directory | Paper | Main result | Checked in Lean | Written proof only |
|---|---|---|---|---|
| [`decision-lists`](decision-lists) | *Bounded independence for decision lists and DNFs* ([PDF](decision-lists/decision-lists.pdf)) | Independence of order `w log² w` fools the first satisfied rule of a width-`w` decision list. Order `log s (log log s)²` fools `s`-term DNFs at constant error. | `DLCheck.listResult` (main estimate) and `DLCheck.dnfResult` (error at most 1/8 for every `s`-term DNF at an explicit order). Statements in `ExpectedDL.lean`. | Small-error corollary (uses a theorem of Tal), lower-bound example, certificate applications. |
| [`constant-depth`](constant-depth) | *Bounded independence for constant-depth circuits via a single Fourier layer* ([PDF](constant-depth/boundary.pdf)) | Independence of order `log^(d-1)(m) log(m/ε)` fools depth-`d` circuits with `m` gates. | `Boundary.transfer`: the finite transfer theorem (Theorem 3), with the bound on one Fourier layer as an explicit hypothesis. Statement in `ExpectedAC.lean`. | Application of Tal's Fourier tail bound, path count, unequal biases, sandwiching polynomials, lower bound. |
| [`binary-span`](binary-span) | *Limited independence and a square-root lower bound for monotone real circuits* ([PDF](binary-span/paper.pdf)) | Monotone real circuits for an explicit binary span function need size `2^Ω(√N)`. | `SharpSpan.Joint.circuit`, `.combined`, and the hitting and sunflower theorems. Statements restated with mathlib definitions only in `ExpectedSpan.lean`, linked in `SpanLink.lean`. | Computability of the matrices, the samplers, proof-complexity theorems, multislices and real-valued leaves. |
| [`binary-span`](binary-span) | *Exponential monotone real formula size for binary span* ([PDF](binary-span/formulas.pdf)) | Monotone real formulas for binary span need exponential size. | `SharpSpan.Joint.formula` and the comparison inequality (`SpanCheck.comparisonResult`, `SpanCheck.formulaResult`). | Proof-complexity consequences and the general-arity statements. |

All four papers are unreviewed preprints. Every Lean declaration listed depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Checking the proofs

In a directory, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

The build prints the axioms used by the main declarations. They should be `propext`, `Classical.choice` and `Quot.sound` only.

All three projects were built this way on 16 December 2026 with Lean 4.28.0 and mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, using a prebuilt copy of mathlib in place of `lake exe cache get`. Each build completed without errors or warnings and printed the three standard axioms for the declarations in the table. Earlier, the main modules were also replayed with `leanchecker`.

`binary-span/check.py` and `binary-span/encoder.py` are small exact finite checks that need only the Python standard library.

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
