# Lean extensions to heat smoothing

The public statements are independent of the proofs. [ExtensionAudit.lean](ExtensionAudit.lean) imports the proofs and checks their types and axioms. The four frozen statements match the archived version byte for byte. The proof files now refer to the sections of [heat.tex](../papers/heat-smoothing/heat.tex).

| Subject | Statement | Proof in the namespace `HeatCube` |
|---|---|---|
| Scalar pairing and generator on signs | [ExpectedGenerator.lean](ExpectedGenerator.lean) | [pairingBound, generatorBound](Generator.lean) |
| Hilbert heat and generator on signs | [ExpectedHilbert.lean](ExpectedHilbert.lean) | [hilbertHeatBound, hilbertGeneratorBound](Hilbert.lean) |
| Time-dependent heat on signs | [ExpectedHeat.lean](ExpectedHeat.lean), original SmallTimeBound | [smallTimeBound](SmallTime.lean) |
| Product energy, pairing, generator and heat | [ExpectedProduct.lean](ExpectedProduct.lean), CoordinateBound | [Replicas.coordinateBound](Products.lean) |
| Hilbert generator and heat on products | [ExpectedProduct.lean](ExpectedProduct.lean), CoordinateHilbertBound | [Replicas.coordinateHilbertBound](Products.lean) |

The cube statements cover every finite number of signs and all real $2\le p<\infty$. The Hilbert statements use the real inner product, which also works on the underlying real space of a complex Hilbert space. Heat statements compare $p$th powers. The new proofs use only the standard axioms of Lean, namely propositional extensionality, classical choice and quotient soundness.

Two independent readers checked a note on the time-dependent bound and a note on products line by line, one reader per paper, before their formalizations. Both reviews passed. The former verified the normalized tensor test, the averaging in time, constants and transfers. The latter checked sample averaging, restriction inequalities, affine change of center, terminal parameters and extension to Hilbert values. These were mathematical reviews. The Lean proof of SmallTimeBound concerns the statement on signs. The Gaussian transfer and derivative corollaries of time.md are outside that statement.

## What the product statements mean

The last section of [ExpectedProduct.lean](ExpectedProduct.lean) is the user-facing formulation. Its data are the expectation of integrable random variables, coordinate averages, and the rule for integrating a fresh independent sample. The theorem quantifies over arbitrary sample types. It requires no finite support, lower bound on atom weights, spectral estimates or given Hoeffding decomposition. Lean derives the decomposition, the spectral form of resampling, the four-sample covariance, and the estimates.

**Formalization boundary.** These theorems use an abstract expectation and independent-copy description of product probability. The product-measure imports fit within the memory cap. The abstract interface keeps the proof elementary because its averaging operators commute pointwise. General product integrals satisfy those identities almost everywhere, so the passage to compatible versions requires the additional construction below. The identification with ordinary product measures and Bochner spaces below is a paper argument. There is no Lean theorem here taking a mathlib product measure as input.

For $m$ factors put $n=2m$ and pair the signs by the map called `block`. Use a sample space $\Omega=\prod_i X_i^4$ with the product of the four independent laws in each coordinate. The two bits in block $i$ index its four slots. For a measurable representative $u$ on $\prod_i X_i$ its observation is
$$
   \tilde u(a,x)=u((a_{i,x_i})_i),
$$
where $x_i$ means the pair of bits. Any fixed choice of slots has the original product law. Take `Law.dom` to be all integrable real functions of $a$ and its average to be expectation, extended linearly to all functions using a vector-space complement. The positivity hypothesis applies only on the integrable domain. The proof checks domain membership whenever it uses positivity.

Take $P,H,Q$ to be the subspaces of lifts of actual measurable representatives in $L^p,L^2,L^{p/(p-1)}$. Inclusion and closure under signed powers are immediate. For any two, possibly different, selections the products in the domain hypotheses are integrable by Hölder. The product average of the $p$th power equals the original moment. The map from representatives to lifts is injective by considering arrays with all slots equal in each coordinate.

The operator $K_S$ called `keep S` integrates out the coordinates outside $S$. Composing two such operators retains the intersection. Its output uses only the slots indexed by $S$. For the fresh-slot identity let two selections differ in one bit of block $i$, with no restrictions on the other bits. Integrate first in the sample slot chosen by the first selection in block $i$. The second observation does not use this sample, so the first factor can be replaced by $K_{[m]\setminus\{i\}}u$. This proves the identity by Fubini, including on nonatomic products.

There is a version issue because the algebraic identities for $K_S$ in Lean are pointwise. It can be resolved simultaneously for every input. In the usual quotient $L^2$, take the Hoeffding projections $Q_T$ of products.md. For each proper $T$ choose a linear section of the space of $T$-components into measurable representatives on just $X_T$. This is possible by choosing representatives of an algebraic basis, since $Q_T u$ has a version on $X_T$. Write $R_T$ for this section lifted back to the full product. For proper $S$ define
$$
   K_S u=\sum_{T\subseteq S} R_T Q_T[u],\qquad K_{[m]}u=u .
$$
Each proper $K_S$ is a version of ordinary averaging, so it preserves $P,H$. Its class is the usual conditional expectation. Applying the formula twice gives $K_SK_U=K_{S\cap U}$ pointwise, using $Q_TQ_V=\mathbf1_{T=V}Q_T$ on classes. The full operator preserves the original representative, including null modifications. Extend each linear operator from lifts in $H$ to all arrays by zero on a complement. No condition is imposed on the extension. For $1\le d\le m$, vanishing of the low Hoeffding components gives $K_Su=0$ pointwise for $|S|<d$. For $d>m$ use the zero representative of the zero class.

The generator in CoordinateBound is $\sum_i(I-K_{[m]\setminus\{i\}})$ and its heat operator is the average of $K_S$ over independently retained coordinates of probability $e^{-t}$. The scalar energy rate is $2^{-18}d/L(d)^2$. The pairing, generator norm and heat norm rate is $(p-1)d/(65536p^2L(d)^2)$.

For Hilbert values, take the three observations of the input, generator and heat output. Scalar projections commute with finite sums and conditional expectations up to null sets. The statement only uses equality of the corresponding scalar moments. The hypothesis called `Regular` follows from strong measurability and $p$-integrability. Each observation takes values essentially in a separable subspace, where increasing finite-dimensional orthogonal projections converge pointwise to the identity. Their norms are dominated by the original norm. Dominated convergence gives the required approximation of each moment. The choice of versions above works for every scalar projection of the input tail.

## Proof differences

* On the cube, [Rotation.lean](Rotation.lean) and [Average.lean](Average.lean) approximate a positive constant on a finite-dimensional sphere by finite averages of rotations of $|\langle e,x\rangle|^p$. Uniform continuity and a finite net of reflections raise any common lower bound if the oscillation remains large. The span of the values suffices on signs. [ProductRotate.lean](ProductRotate.lean) and [ProductHilbert.lean](ProductHilbert.lean) pass this comparison through expectation and finite-dimensional projection.
* [TimePeak.lean](TimePeak.lean) compares a maximum of a weighted moment at $s$ with the earlier value at $s-\tau$. At a late maximum the output test forces a strictly negative derivative, contradicting the nonnegative left derivative. This avoids tensor powers.
* [Decompose.lean](Decompose.lean) recursively subtracts all proper subcomponents from $K_S$. [CoordinateLift.lean](CoordinateLift.lean) proves the spectral identities. [Slots.lean](Slots.lean) and [SlotPair.lean](SlotPair.lean) compute the coincidence factor in the four-sample construction.
* [AffineMass.lean](AffineMass.lean) replaces complex analysis by two finite binomial expansions. If $a(z)=b(1/4+3z/4)$, $z^d$ divides $b$, and $M_w$ denotes absolute coefficient mass weighted by $w^j$, then
$$
 M_{1/9}(a)\le M_{1/3}(b)\le (2/3)^d M_{1/2}(b)\le (2/3)^d M_1(a).
$$
  Convexity yields $M_w(a)\le e^{-d(1-w)/9}M_1(a)$. The thinning argument uses this decay and the cost $e^{8k/2^j}$ of the marked blocks. [ReplicaParams.lean](ReplicaParams.lean) checks small and large $d$ separately.
* [ProductCurve.lean](ProductCurve.lean) proves moment continuity by two applications of Young's inequality. [ProductFlow.lean](ProductFlow.lean) differentiates a finite scalar sum touching the weighted moment from below at its maximum. The proof never exchanges a derivative with an abstract expectation.

## Replay

See [README.md](README.md) for the proof map and how to check.
