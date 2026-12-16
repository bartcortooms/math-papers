# Math papers

Papers by Bart Cortooms (ORCID 0009-0008-6990-7790) with their LaTeX sources and Lean 4 formalizations. The proofs, formalizations and text were produced primarily by AI systems under the author's direction. None of the papers has been peer reviewed, and no claim of priority has been externally confirmed.

Each directory is a Lake project pinned to Lean 4.28.0 and mathlib v4.28.0.

## Contents

| Directory | Paper | What Lean checks |
|---|---|---|
| [`decision-lists`](decision-lists) | *Bounded independence for decision lists and DNFs* ([PDF](decision-lists/decision-lists.pdf)) | `DLCheck.listResult`: the main estimate for the first satisfied rule of a width-`w` decision list. `DLCheck.dnfResult`: error at most 1/8 for every `s`-term DNF at an explicit order of independence. Statements are in `ExpectedDL.lean`. |
| [`constant-depth`](constant-depth) | *Bounded independence for constant-depth circuits via a single Fourier layer* ([PDF](constant-depth/boundary.pdf)) | `Boundary.transfer`: the finite transfer theorem (Theorem 3), with the bound on one Fourier layer as an explicit hypothesis. Statement in `ExpectedAC.lean`. |
| [`binary-span`](binary-span) | *Limited independence and a square-root lower bound for monotone real circuits* ([PDF](binary-span/paper.pdf)) and *Exponential monotone real formula size for binary span* ([PDF](binary-span/formulas.pdf)) | `SharpSpan.Joint.circuit`, `.formula`, `.combined` and the hitting and sunflower theorems. Statements are restated using only mathlib definitions in `ExpectedSpan.lean` and linked in `SpanLink.lean`. |

## What is not formalized

* **Decision lists.** The small-error corollary uses a theorem of Tal. It, the lower-bound example and the certificate applications have written proofs only.
* **Constant depth.** The application of Tal's Fourier tail bound, the path count for circuits, the treatment of unequal biases, the sandwiching polynomials and the lower bound have written proofs only.
* **Binary span.** Computability of the matrices, the samplers, the proof-complexity theorems and the results on multislices and real-valued leaves have written proofs only.

## Checking the proofs

In a directory, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

The build prints the axioms used by the main declarations. They should be `propext`, `Classical.choice` and `Quot.sound` only.

The sources in this repository were checked by compiling every module in dependency order with `lean` 4.28.0 against a prebuilt mathlib v4.28.0, and by replaying the main modules with `leanchecker`. The `lake build` route above is the intended way to reproduce this. It has not been run on this exact layout, and the `constant-depth` lakefile was written for this repository.

`binary-span/check.py` and `binary-span/encoder.py` are small exact finite checks that need only the Python standard library.

## Building the papers

Each paper builds with pdfLaTeX. `binary-span/paper.tex` and `binary-span/formulas.tex` input `encoder.tex`, `cutting.tex` and `sparse.tex` from the same directory.
