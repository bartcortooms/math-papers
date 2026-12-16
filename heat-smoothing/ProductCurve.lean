import ProductNorm
import TimePeak

/-!
# Scalar tests and continuity of the product heat curve

For the product extension of §5, (2) of `heat.tex`, the expectation is an abstract
linear functional with positivity on an integrable domain. To justify the time
argument in `products.md`, §3, we differentiate finite sums of scalar pairings
and squeeze the pth moment between continuous bounds. `ProductFlow` then uses
a fixed test at a maximum of a weighted moment.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

open Filter Topology

/-- Domain check for the product proof of §5, (2). The projections preserve
the p-integrable class, so their finite heat sum does too, even for real times below zero. -/
lemma flowMem (hf : f ∈ A.P) (t : ℝ) : A.flow t f ∈ A.P :=
  A.P.sum_mem fun S _ => A.P.smul_mem _ (A.stableP _ hf S)

/-- Product counterpart of the multiplier formula in §1 of `heat.tex`, used in
§5 for (2). A second projection selects just the matching term in the heat sum. -/
lemma flowProj (hf : f ∈ A.P) (t : ℝ) (S : Finset (Fin m)) :
    A.proj S (A.flow t f) = Real.exp (-t*S.card) • A.proj S f := by
  simp only [Independent.flow, map_sum, map_smul, A.project _ (A.incl hf)]
  rw [sum_eq_single S]
  · simp
  · intro T _ ht; simp [Ne.symm ht]
  · simp

/-- Auxiliary differentiation rule for §5, (2) on products. For a fixed test g,
the pairing with the heat curve has derivative equal to the pairing with −Dfₜ.
Only the finitely many scalar exponential coefficients depend on time. -/
lemma derivTest (hf : f ∈ A.P) (g : ArrayFn Ω n) (t : ℝ) :
    HasDerivAt (fun s => dot A.law (A.flow s f) g) (-dot A.law (A.gen (A.flow t f)) g) t := by
  simp only [Independent.gen, flowProj hf]
  simp only [Independent.flow, dotSum, dotScale, ← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro S _
  refine ((((hasDerivAt_neg' t).mul_const (S.card:ℝ)).exp).mul_const _).congr_deriv ?_
  ring

/-- Upper estimate for the continuity argument in the product proof of §5, (2).
The changes of the spectral multipliers control the moment at s in terms of the
moment at t and the moments of the individual components. -/
lemma flowChange (hp : 2 ≤ p) (hf : f ∈ A.P) (s t : ℝ) :
    eMoment A.law p (A.flow s f) *
      (1-∑ S : Finset (Fin m), |Real.exp (-s*S.card)-Real.exp (-t*S.card)| * (p-1)) ≤
    eMoment A.law p (A.flow t f) + ∑ S : Finset (Fin m),
      |Real.exp (-s*S.card)-Real.exp (-t*S.card)| * eMoment A.law p (A.proj S f) := by
  let G := norming p (A.flow s f)
  have hTouch : eMoment A.law p (A.flow s f) = dot A.law (A.flow s f) G :=
    (normingEq _ hp _).symm
  have hYoung := youngPair hp (flowMem hf t) (flowMem hf s)
  -- Keep G fixed while expanding the first argument of both pairings over the spectrum.
  have hDifference : p * dot A.law (A.flow s f) G - p * dot A.law (A.flow t f) G ≤
      ∑ S : Finset (Fin m), |Real.exp (-s*S.card)-Real.exp (-t*S.card)| *
        (eMoment A.law p (A.proj S f) + (p-1)*eMoment A.law p (A.flow s f)) := by
    conv_lhs => simp only [Independent.flow, dotSum, dotScale, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro S _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (absYoung hp (A.stableP f hf S) (flowMem hf s))
      (abs_nonneg _))
    rw [← abs_mul]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    unfold G; ring
  -- Collect all multiples of the moment at s on the left.
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at hDifference
  change p * dot A.law (A.flow t f) G ≤ _ at hYoung
  rw [← sum_mul]
  linarith only [hDifference,hYoung,congrArg (fun r => p*r) hTouch]

/-- Continuity needed for the maximum argument proving the product analogue of
§5, (2). Squeeze the pth moment between Young's bound with a fixed test and the
quotient supplied by `flowChange`. Both agree with the moment at t. -/
lemma flowCont (hp : 2 ≤ p) (hf : f ∈ A.P) : Continuous (fun t => eMoment A.law p (A.flow t f)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let R := eMoment A.law p (A.flow t f)
  -- U and V are the right side and the left coefficient in flowChange.
  let U := fun s : ℝ => R + ∑ S : Finset (Fin m),
    |Real.exp (-s*S.card)-Real.exp (-t*S.card)| * eMoment A.law p (A.proj S f)
  let V := fun s : ℝ => 1-∑ S : Finset (Fin m),
    |Real.exp (-s*S.card)-Real.exp (-t*S.card)| * (p-1)
  have hU : Continuous U := by unfold U; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have hDenAt : V t = 1 := by simp [V]
  have hNumAt : U t = R := by simp [U]
  have hUpper : Tendsto (fun s => U s / V s) (𝓝 t) (𝓝 R) := by
    simpa only [hNumAt, hDenAt, div_one] using
      (hU.tendsto t).div (hV.tendsto t) (by rw [hDenAt]; norm_num)
  -- Freeze the test at time t. The lower bound is differentiable and touches R at t.
  have hLower : Tendsto (fun s => p * dot A.law (A.flow s f) (norming p (A.flow t f)) -
      (p-1)*R) (𝓝 t) (𝓝 R) := by
    have hDeriv := ((derivTest hf (norming p (A.flow t f)) t).const_mul p).sub_const ((p-1)*R)
    have hTouch : p * dot A.law (A.flow t f) (norming p (A.flow t f)) - (p-1)*R = R := by
      rw [normingEq _ hp]; unfold R; ring
    simpa only [hTouch] using hDeriv.continuousAt.tendsto
  -- Young's inequality holds for all s. For the upper bound we need V positive only near t.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · exact Eventually.of_forall fun s => sub_le_iff_le_add.mpr (youngPair hp (flowMem hf s) (flowMem hf t))
  · have hPositive : 0 < V t := by rw [hDenAt]; norm_num
    filter_upwards [(hV.tendsto t).eventually (lt_mem_nhds hPositive)] with s hs
    exact (le_div_iff₀ hs).mpr (flowChange hp hf s t)
end
end HeatCube.Replicas
