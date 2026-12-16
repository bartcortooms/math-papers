import ReplicaMean

/-!
# Low-degree projection and the cost of resampling

This is the product counterpart of `heat.tex` §4, equation (8) (`near`)
and the proof of (3) (`energy`). In `products.md` §§1 and 3, four samples
represent each coordinate. A Walsh monomial on the selectors has block degree
equal to the number of distinct coordinates its signs select. The energy uses
the original product levels. The identity `M.replica` relates the two gradings.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

variable {f : ArrayFn Ω n}

/-- Product extension of the projection step in §4, proof of (3) (`energy`).
Retaining product levels through `k` gives block degree at most `k` for every
sample array. The squared norm cannot increase, and the discarded squared
norm is at most the energy divided by `k + 1`. -/
lemma proj (hf : f ∈ M.H) (k : ℕ) :
    ∃ g ∈ M.H, (∀ a S, k < (S.image M.block).card → coeff (g a) S = 0) ∧
      dot M.law g g ≤ dot M.law f f ∧
      dot M.law (f-g) (f-g) ≤ energyAt M f / ((k:ℝ)+1) := by
  let t := (range (m+1)).filter (fun i => i ≤ k)
  let g := ∑ i ∈ t, M.part i f
  have hKept : ∀ i ∈ t, i ≤ m ∧ i ≤ k := by simp [t]
  have hKeptMass : dot M.law g f = ∑ i ∈ t, dot M.law (M.part i f) f := dotSum _ _ _ _
  -- Pair each retained level with the projection. Only its own term survives.
  have hProjection : dot M.law g g = dot M.law g f := by
    rw [hKeptMass]; unfold g; rw [dotSum]
    apply sum_congr rfl
    intro i hi
    rw [dotComm, dotSum, sum_eq_single_of_mem i hi, partSelf hf (hKept i hi).1]
    intro j hj hji; exact M.orth _ hf j (hKept j hj).1 i (hKept i hi).1 hji
  -- Check the block degree on each array, then the two averaged norm estimates.
  refine ⟨g, M.H.sum_mem (fun i hi => M.stable _ hf i (hKept i hi).1), ?_, ?_, ?_⟩
  · intro a S hS
    simp only [g, sum_apply, coeff, sum_mul, mean_sum]
    exact sum_eq_zero fun i hi => M.degree _ hf i (hKept i hi).1 a S ((hKept i hi).2.trans_lt hS)
  · rw [hProjection, hKeptMass, ← partSum hf]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => partPos hf (by simpa using hi))
  · have hPythagoras : dot M.law (f-g) (f-g) = dot M.law f f - dot M.law g f := by
      have hSymm := dotComm M.law g f
      simp only [dot, Pi.sub_apply, sub_mul, mul_sub, mean_sub, avSub] at hSymm hProjection ⊢
      linarith
    -- Discarded levels have index at least k + 1. Compare their mass to energy.
    rw [hPythagoras, hKeptMass, ← partSum hf, le_div_iff₀ (by positivity),
      show t = (range (m+1)).filter (fun i => i ≤ k) from rfl,
      sum_filter, ← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro i hi
    have hMass := partPos hf (i := i) (by simpa using hi)
    split_ifs with hLow
    · rw [sub_self, zero_mul]; positivity
    · rw [sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_le.mp hLow) hMass

/-- Product auxiliary for §1 (3) (`energy`). Nonnegative level masses
give nonnegative energy, including when the input moment vanishes. -/
lemma energyPos (hf : f ∈ M.H) : 0 ≤ energyAt M f :=
  sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (partPos hf (by simpa using hi))

/-- Product version of the last inequality in §4 (8) (`near`).
Resampling a selector with probability `δ` retains its sample with probability
`1 - 3δ/4`. Hence the loss at level `i` is at most `δ * i` times its mass. -/
lemma noiseCost (hf : f ∈ M.H) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    dot M.law f f - levelPair M.law M.block f f (1-δ) ≤ δ * energyAt M f := by
  rw [M.replica f f (.inr ⟨hf,hf⟩), ← partSum hf, ← sum_sub_distrib, energyAt, mul_sum]
  apply sum_le_sum
  intro i hi
  have hMass := partPos hf (i := i) (by simpa using hi)
  -- Bernoulli's inequality controls the loss from the coincidence factor.
  have hRetention : 1 - δ * (i:ℝ) ≤ (1/4 + 3/4*(1-δ))^i := by
    rw [show (1:ℝ)/4 + 3/4*(1-δ) = 1 + (-3/4*δ) by ring]
    refine le_trans ?_ (one_add_mul_le_pow (a := -3/4*δ) (by linarith) i)
    nlinarith [mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) i)]
  linarith [mul_le_mul_of_nonneg_right hRetention hMass]

end
end HeatCube.Replicas
