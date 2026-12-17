# Almost linear heat smoothing on the Hamming cube

The paper: [heat.pdf](heat.pdf), source [heat.tex](heat.tex).

The Lean proof is in its own repository, on Lean 4.37.0 and mathlib v4.37.0:
**https://github.com/bartcortooms/heat-smoothing-lean**

That repository has the 57 proof modules, a `Challenge.lean` that states five
results of Theorem 1 using only mathlib, and a `Solution.lean` that proves
them. `lake comparator` accepts the solution against the challenge with Lean's
kernel and the independent checkers NanoDa and con-ron. Its README has the
proof map and the commands to check it.

An earlier version of the Lean project for Lean 4.28.0 was in this directory
until commit `d81e523`; it remains in the history.

Not in Lean: the second proof (Section 6) and the upper bound (Section 7).
