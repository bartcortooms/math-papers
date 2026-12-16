import GainDerivative
import GainContract
import GainMask
import GainTail

/-! The two orientations of the masked commutator. Both have an
exponential gain at every order of differentiation. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
  {L W k j l a b : ℕ} {R T F : Fn ι} {pick f p : I → Fn ι} {φ : ℤ → ℝ}

private theorem clipped {J : ℕ} (ht : Sample J T) (g : Fn ι)
    (hg : ∀ x, g x = 0 ∨ g x = 1) :
    (∑ S, (topCoeff T g J j S)^2) ≤ 1 := by
  refine le_trans ?_ ((bessel ht.nn ht.moments g).trans (bit_norm ht.nn ht.total hg))
  apply sum_le_sum
  intro S _
  unfold topCoeff ReviewMask.high
  split
  · exact le_rfl
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private theorem clipped_fair (J : ℕ) (g : Fn ι) :
    (∑ S, (topCoeff (Q ι) g J j S)^2) ≤ tailSq j g := by
  rw [tailSq, upperSets, sum_filter]
  apply sum_le_sum
  intro S _
  unfold topCoeff ReviewMask.high coeff
  split
  · split
    · exact le_rfl
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  · norm_num

private theorem pay (l : ℕ) : Real.exp (-10*(l:ℝ)) ≤ ((1/2:ℝ)^l)^2 := by
  rw [mul_comm, Real.exp_nat_mul, ← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp 10]

set_option maxHeartbeats 700000 in
theorem gain_pair (hl : 1 ≤ l) (hlL : l ≤ L) (hw : L ≤ W) (hk : W ≤ k)
    (htk : (64*cost*harm (2*W))^2 * W ≤ (1/128:ℝ)^2 * k)
    (hs : Smooth W k φ) (hr : Sample (2*k+W) R) (ht : Sample (2*k+W) T)
    (fam : Family L W F pick f p) (dr : Ready L W R f p)
    (hg : Gain j l pick f) (hj : 1 ≤ j) (orient : R = Q ι ∨ T = Q ι)
    (h : 1 ≤ a+b) (hu : a+b ≤ 2*W) :
    |Review.contraction R pick p (Y φ (topCoeff T (fun x => 1-F x) (2*k+W) j) b) a b| ≤
      (1/2:ℝ)^l * (1/128:ℝ)^(a+b) := by
  let g : Fn ι := fun x => 1-F x
  have gb (x) : g x = 0 ∨ g x = 1 := by
    rcases fam.boolean x with h|h <;> simp [g,h]
  have hc : 0 ≤ cost := le_trans zero_le_one cost_ge
  have factor := pair_scalar (hl.trans (hlL.trans hw)) hk cost_ge
    (by norm_num : (0:ℝ) ≤ 1/128) htk h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  refine le_trans ?_ (mul_le_mul (pay l) factor (by positivity) (sq_nonneg _))
  have yb := y_high (j := j) (T := T) hs hr.moments g hu
  rcases orient with rfl | rfl
  · have support (S : Finset ι) (hS : S.card < j) : topCoeff T g (2*k+W) j S = 0 :=
      if_neg (not_le.mpr hS)
    refine (projected_contraction pick p φ _ support).trans ?_
    have y := yb.trans (mul_le_of_le_one_left (by positivity) (clipped ht g gb))
    rw [← mul_assoc]
    exact mul_le_mul (projected_derivative hl hlL hw fam dr hg h hu) y
      (sum_nonneg fun _ _ => mul_nonneg (hr.nn _) (sum_nonneg fun _ _ => by
        split <;> first | exact sq_nonneg _ | exact le_rfl)) (by positivity)
  · refine (Review.selected_simultaneous derivative L W R f p (hl.trans hlL) hw fam.card
      hr.nn hr.total (match_down hr.moments (by omega)) fam.child fam.low dr.approx dr.joint
      fam.restricted pick fam.bit fam.unique _ a b h).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply yb.trans
    have gm := (clipped_fair (j := j) (2*k+W) g).trans (miss_gain hj fam hg)
    exact mul_le_mul_of_nonneg_right (gm.trans (Real.exp_le_exp.mpr
      (by linarith only [Nat.cast_nonneg (α:=ℝ) l]))) (by positivity)

#print axioms gain_pair
end
end CircuitTransfer
