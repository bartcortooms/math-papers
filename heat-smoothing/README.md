# Heat smoothing on the sign cube

Start with the statement you want to check. Numbers below refer to [heat.tex](heat.tex) ([PDF](heat.pdf)). The proof follows §§1–5. Sections 6 and 7, on a different proof and upper bounds, are outside this development. The last two groups are extensions mentioned in §8.

## Statements

- [StandardStatement.lean](StandardStatement.lean) — Theorem 1 (2), written out using finite sums and real p-th roots. The note about unavailable modules describes the original build.
- [MathlibStatement.lean](MathlibStatement.lean) — The same scalar estimate with uniform probability, integrals and mathlib’s `eLpNorm`.
- [ExpectedHeat.lean](ExpectedHeat.lean) — The cube, signed powers, the homogeneous energy inequality (3), the p-th power of the heat bound (2) and the separate small-time estimate.
- [ExpectedGenerator.lean](ExpectedGenerator.lean) — The scalar pairing (1) and generator norm bound (2).
- [ExpectedHilbert.lean](ExpectedHilbert.lean) — Heat and generator estimates (2) for real inner product spaces.
- [ExpectedThinning.lean](ExpectedThinning.lean) — Lemma 3 and the stronger weighted induction statement.
- [ExpectedProduct.lean](ExpectedProduct.lean) — Product hypotheses and estimates. Start at `Coordinates` for the scalar and Hilbert conclusions.

The four original statement files (`ExpectedHeat`, `ExpectedGenerator`, `ExpectedHilbert`, `StandardStatement`) are byte-identical to the version first replayed on 16 December 2026. In particular their references to `short.md` use the earlier numbering. The energy theorem here is a **weak inequality** for arbitrary normalization, including the zero function. The strict normalized inequality in the paper implies it. The weak form suffices for (1) and (2). Lean proves the pairing (1) for real scalars. It proves both inequalities in (2) for real inner product spaces by finite rotation averages in place of the Gaussian argument. The vector pairing in (1) is outside the formal statements.

## Proof map

### §1. Notation and multipliers

- [Fourier.lean](Fourier.lean) — Identify the cube mean with mathlib’s expectation, then prove Walsh orthogonality, inversion and Parseval.
- [Noise.lean](Noise.lean) — Compute the noise kernel, its Dirichlet form and the contraction used in §§2 and 4.

### §2. Erasure, Lemma 2

- [Weights.lean](Weights.lean) — Evaluate the independent subset weights and their generating functions.
- [Restrict.lean](Restrict.lean) — Compute the Fourier expansion after restriction to one subcube.
- [Bonami.lean](Bonami.lean) — Prove the fourth moment inequality used in (4).
- [Erasure.lean](Erasure.lean) — Average over restrictions to obtain the generating function estimate (5).

### §3. Thinning, Lemma 3

- [Thin.lean](Thin.lean) — Propagate an initial exponential bound through binomial thinning and read out the constant coefficient.
- [Link.lean](Link.lean) — Combine erasure with thinning to obtain (6).

### §4. From two points to the energy estimate

- [TwoPoint.lean](TwoPoint.lean) — Prove the upper comparison in (7), used in erasure and the projection argument.
- [Lower.lean](Lower.lean) — Prove the lower comparison in (7), used for the generator.
- [Project.lean](Project.lean) — Estimate the error from discarding high levels and prove the near-pairing bound (8).
- [Final.lean](Final.lean) — Choose the dyadic cutoff, derive the contradiction at low energy and rescale to `energyBound`.

### §5. Pairing, heat and Hilbert estimates

- [Pairing.lean](Pairing.lean) — Pass from the two-point inequality to a generator pairing by differentiating a scalar noise correlation.
- [HeatFlow.lean](HeatFlow.lean) — Differentiate the moment along the heat flow and integrate the resulting inequality.
- [Generator.lean](Generator.lean) — Deduce (1) and the norm lower bound in (2).
- [Rotation.lean](Rotation.lean) — Construct finite rotation averages on the sphere and improve a common lower bound using a net.
- [Average.lean](Average.lean) — Approximate a positive constant on the sphere and transfer scalar comparisons to sums of norm powers.
- [Hilbert.lean](Hilbert.lean) — Commute projection with the multipliers and deduce both Hilbert inequalities.
- [Bridge.lean](Bridge.lean) — Take p-th roots of the scalar moment bound and simplify the rate.
- [BridgeAudit.lean](BridgeAudit.lean) — Check the type and axioms of `standardHeatBound`.
- [MathlibBridge.lean](MathlibBridge.lean) — Compute the uniform integral and extended norm to convert the finite-sum result.
- [MathlibAudit.lean](MathlibAudit.lean) — Check the type and axioms of `mathlibHeatBound`.

### §8. Time-dependent extension (not in the paper)

- [TimeTest.lean](TimeTest.lean) — Test the output of a short heat step against its normalized signed power.
- [TimeParams.lean](TimeParams.lean) — Choose the time step and compare the time and degree logarithms.
- [TimePeak.lean](TimePeak.lean) — Bound the energy at a maximum of a weighted moment and test the left derivative.
- [SmallTime.lean](SmallTime.lean) — Combine the degree regimes for the time-dependent cube estimate.

### §8. [Product extension](Product.md)

- [AffineMass.lean](AffineMass.lean) — Bound the absolute coefficient mass after changing the center of the polynomial.
- [AffineThin.lean](AffineThin.lean) — Feed the shifted initial bound into the common thinning induction.
- [BlockErase.lean](BlockErase.lean) — Prove the erasure estimate when a coordinate is selected by a block of bits.
- [ReplicaMean.lean](ReplicaMean.lean) — Give the algebra of integrable observations and their expected pairings.
- [ReplicaErase.lean](ReplicaErase.lean) — Average the block erasure estimate over independent sample arrays.
- [ReplicaThin.lean](ReplicaThin.lean) — Apply shifted thinning to the averaged generating polynomial.
- [ReplicaParams.lean](ReplicaParams.lean) — Verify the product cutoffs and constants in both degree regimes.
- [ReplicaGap.lean](ReplicaGap.lean) — Compare a restriction error to a signed-power gap.
- [ReplicaProject.lean](ReplicaProject.lean) — Estimate the discarded part of the projected signed power.
- [ReplicaCompare.lean](ReplicaCompare.lean) — Combine the block gap and projection estimates into a lower bound for the test.
- [ProductEnergy.lean](ProductEnergy.lean) — Compare that lower bound with thinning to obtain the product energy estimate.
- [Slots.lean](Slots.lean) — Describe uniform choices among four slots and compute their coincidence probability.
- [SlotPair.lean](SlotPair.lean) — Convert slot coincidences to the block covariance identity.
- [ProductModel.lean](ProductModel.lean) — Assemble the level model from centered subset projections.
- [Decompose.lean](Decompose.lean) — Construct the subset projections recursively from coordinate averages.
- [CoordinateLift.lean](CoordinateLift.lean) — Verify the decomposition, generator and heat identities for those projections.
- [ProductPair.lean](ProductPair.lean) — Deduce the product pairing inequality.
- [ProductNorm.lean](ProductNorm.lean) — Use Young’s inequality to pass to the generator norm.
- [ProductCurve.lean](ProductCurve.lean) — Prove continuity of the moment and differentiate fixed scalar tests.
- [ProductFlow.lean](ProductFlow.lean) — Compare a supporting test at a maximum with the weighted moment to get heat decay.
- [ProductRotate.lean](ProductRotate.lean) — Transfer the sphere approximation through expectation in finite dimension.
- [ProductHilbert.lean](ProductHilbert.lean) — Approximate by finite-dimensional projections and obtain the Hilbert estimates.
- [Products.lean](Products.lean) — Combine the coordinate construction and both product theorems.
- [ExtensionAudit.lean](ExtensionAudit.lean) — Check the energy, heat, generator, pairing, Hilbert, small-time and product declarations.

## How to check

With Lean 4.28.0 (see `lean-toolchain`) and `lake`:

    lake exe cache get
    lake build

This fetches the precompiled mathlib v4.28.0 and compiles the 57 modules in the order of `modules.txt`. The three audit modules print the type of each theorem and the axioms it depends on; every line should end with `[propext, Classical.choice, Quot.sound]`. Peak memory was below 3 GB with one thread.

The finite-product statements assume the identities collected in `Coordinates`. [Product.md](Product.md) explains the paper argument for realizing them on ordinary product measures; there is no Lean theorem here that takes a mathlib product measure as input.
