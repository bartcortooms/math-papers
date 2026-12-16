import WChebDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Evaluate the scaled Chebyshev polynomials on a uniform angular grid.
The product of two cosine modes has frequencies at most twice the width.
Taking one more sample than this makes every nonconstant mode sum to zero.
-/
namespace Witness
noncomputable section
open Finset Real

private theorem tc_cos (x : ℝ) (n : ℕ) :
    tc (cos x / 2) n = cos ((n : ℝ) * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tc]
  | one => simp [tc]; ring
  | more n h h' =>
    rw [tc, h', h]
    push_cast
    have q := two_mul_cos_mul_cos (((n:ℝ) + 1) * x) x
    rw [show ((n:ℝ) + 1) * x - x = (n:ℝ) * x by ring,
        show ((n:ℝ) + 1) * x + x = ((n:ℝ) + 2) * x by ring] at q
    linarith

private def angle (N i : ℕ) : ℝ := (i:ℝ) * (2 * π / N)

/-- Multiply by twice the sine of the half step to obtain a telescoping
difference. For every frequency strictly between zero and N this sine
is positive and the endpoints differ by a whole number of periods. -/
private theorem mode_sum {N m : ℕ} (hm : m < N) :
    (∑ i : Fin N, cos ((m:ℝ) * angle N i.val)) = if m = 0 then (N:ℝ) else 0 := by
  by_cases h : m = 0
  · simp [h]
  have hp : 0 < m := Nat.pos_of_ne_zero h
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp.trans hm
  let a := (m:ℝ) * π / N
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < π := by
    apply (div_lt_iff₀ hn).mpr
    rw [mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) pi_pos
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha ha'
  let F (i : ℕ) := sin ((i:ℝ) * (2*a) - a)
  have ends : F N = F 0 := by
    have period : (N:ℝ) * (2*a) = (m:ℝ) * (2*π) := by
      unfold a
      field_simp
    unfold F
    rw [period, sin_nat_mul_two_pi_sub]
    simp
  rw [if_neg h, ← Finset.sum_range (fun i => cos ((m:ℝ) * angle N i))]
  apply mul_left_cancel₀ (show 2 * sin a ≠ 0 by positivity)
  rw [mul_zero, Finset.mul_sum]
  calc
    _ = ∑ i ∈ range N, (F (i+1) - F i) := by
      apply sum_congr rfl
      intro i _
      unfold F
      rw [sin_sub_sin]
      push_cast
      rw [show (((i:ℝ)+1)*(2*a)-a - ((i:ℝ)*(2*a)-a))/2 = a by ring,
          show (((i:ℝ)+1)*(2*a)-a + ((i:ℝ)*(2*a)-a))/2 = (m:ℝ) * angle N i by
            unfold angle a
            ring]
    _ = 0 := by rw [sum_range_sub, ends, sub_self]

private theorem gap_sum {N k j : ℕ} (hk : k < N) (hj : j < N) :
    (∑ i : Fin N, cos ((k:ℝ) * angle N i.val - (j:ℝ) * angle N i.val)) =
      if j = k then (N:ℝ) else 0 := by
  rcases lt_trichotomy j k with h | h | h
  · have q := mode_sum (N := N) (m := k-j) (by omega)
    rw [if_neg (by omega : k-j ≠ 0)] at q
    rw [if_neg h.ne]
    simpa only [Nat.cast_sub h.le, sub_mul] using q
  · simp [h]
  · have q := mode_sum (N := N) (m := j-k) (by omega)
    rw [if_neg (by omega : j-k ≠ 0)] at q
    rw [if_neg h.ne']
    simp only [Nat.cast_sub h.le, sub_mul] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro i _
    rw [← cos_neg, neg_sub]

/-- The constant mode requires half the normalization of all higher modes. -/
private def coeff (k : ℕ) (x : ℝ) : ℝ := if k = 0 then 1 else 2 * cos ((k:ℝ) * x)

private theorem coeff_bound (k : ℕ) (x : ℝ) : |coeff k x| ≤ 2 := by
  unfold coeff
  split
  · norm_num
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_cos_le_one ((k:ℝ) * x)]

private theorem raw_dual {N k j : ℕ} (h : k+j < N) :
    (∑ i : Fin N, coeff k (angle N i.val) * tc (cos (angle N i.val) / 2) j) =
      if j = k then (N:ℝ) else 0 := by
  simp_rw [tc_cos]
  by_cases hk : k = 0
  · subst k
    simpa [coeff] using mode_sum (N := N) (m := j) (by omega)
  have plus := mode_sum h
  rw [if_neg (by omega : k+j ≠ 0)] at plus
  simp only [Nat.cast_add, add_mul] at plus
  simp only [coeff, if_neg hk, two_mul_cos_mul_cos, sum_add_distrib]
  rw [gap_sum (by omega) (by omega), plus, add_zero]

theorem grid_exists : GridExists := by
  intro W
  let N := 2*W + 1
  have hn : 0 < (N:ℝ) := by unfold N; positivity
  refine ⟨{
    size := N
    node := fun i => cos (angle N i.val) / 2
    wt := fun k i => (1/(N:ℝ)) * coeff k (angle N i.val)
    small := ?_
    norm := ?_
    dual := ?_
  }⟩
  · intro i
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by norm_num)
  · intro k _
    calc
      _ ≤ ∑ _i : Fin N, (1/(N:ℝ)) * 2 := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (N:ℝ))]
        exact mul_le_mul_of_nonneg_left (coeff_bound _ _) (by positivity)
      _ = 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_one_div, div_self hn.ne', one_mul]
  · intro k j hk hj
    have h : k+j < N := by unfold N; omega
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, raw_dual h]
    split
    · exact one_div_mul_cancel hn.ne'
    · rw [mul_zero]

#print axioms grid_exists

end
end Witness
