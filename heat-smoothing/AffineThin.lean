import AffineMass

/-!
# Thinning after the change of center

This is the product version of §3, Lemma 3 (`thin`) of `heat.tex`, used in
`products.md` §§2–3. The affine change of variable can create low coefficients.
We therefore use `Data n 0 J B ν` with no support restriction. The estimate
on the initial absolute mass replaces the support condition.

The induction in `HeatThinning.propagate` (Thin.lean) tracks the estimate at every radius in [0,1].
The last step specializes the real decay parameter to `d/9` and reads off
the constant coefficient at radius zero.
-/

namespace HeatCube.Affine
open Finset HeatThinning
noncomputable section
variable {n J : ℕ} {B : ℝ} {ν : ℕ → ℕ → ℝ}

/-- Product extension of §3, Lemma 3 (`thin`). The order-`d` zero of the
original polynomial gives decay `d/9` for the shifted mass. Evaluate the
propagated estimate at `w = 0` to bound the last constant coefficient. -/
theorem shifted {d : ℕ} {b : ℕ → ℝ} (h : Data n 0 J B ν)
    (hs : ∀ z, eval n (ν 0) z = eval n b (1/4+3/4*z))
    (ht : ∀ i < d, b i = 0) :
    |ν J 0| ≤ Real.exp ((B*((J:ℝ)+1) - d/9/((J:ℝ)+1)) / 2^J) := by
  have initialDecay : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      M n ν 0 w ≤ Real.exp (B - d/9 * (1-w)) := by
    intro w hw hw'
    have totalAtZero : M n ν 0 1 ≤ Real.exp B := by simpa using h.total 0 (Nat.zero_le J)
    refine (interpolate _ (atSmall _ _ hs ht) hw hw').trans ?_
    refine (mul_le_mul_of_nonneg_left totalAtZero (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have lastBound := propagate (by positivity) h initialDecay J le_rfl 0 le_rfl zero_le_one
  rw [mass_zero] at lastBound
  simpa [add_comm] using lastBound

end
end HeatCube.Affine
