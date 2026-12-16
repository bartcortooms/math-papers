import ExpectedGain
import TransferBudget

/-! The leading term of the sharp cutoff alone pays the harmonic cost.
The second term supplies the requested distance from the width. -/
namespace CircuitTransfer
open Finset

private theorem gain_harm (n : ℕ) : harm n ≤ 1 + (Nat.log 2 n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2
    · rw [Nat.log_of_lt small]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [harm]
    have tail : harm n ≤ harm (n/2) + 1 := by
      unfold harm
      conv_lhs => rw [← Nat.add_sub_of_le (by omega : n/2 ≤ n), sum_range_add]
      apply add_le_add_right
      calc
        _ ≤ ∑ _i ∈ range (n-n/2), (1:ℝ) / ((n/2:ℕ) + 1 : ℝ) := by
          apply sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show n/2+1 ≤ n/2+i+1 by omega)
        _ ≤ 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one,
            div_le_one (by positivity)]
          exact_mod_cast (show n-n/2 ≤ n/2+1 by omega)
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n), Nat.cast_add,
      Nat.cast_one, ← add_assoc]
    exact tail.trans (add_le_add_left (ih (n/2) (by omega)) 1)

/-- The factor 1/128 is needed even at the zero-error-parameter cutoff. -/
private theorem base_fit {d h : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) :
    (64*cost*harm (2*AC.width d h))^2 * (AC.width d h:ℝ) ≤
      (1/128:ℝ)^2 * (AC.cutoff d h 0:ℝ) := by
  have hc : 64 * cost ≤ (1/128:ℝ) * 2^64 := by
    have low : (1/2:ℝ) ≤ Real.exp (-1/2) := by
      linarith only [Real.add_one_le_exp (-1/2)]
    have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) low 22
    rw [← Real.exp_nat_mul, show ((22:ℕ):ℝ)*(-1/2) = -11 by norm_num] at lower
    rw [cost, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [lower]
  have scale_pos : 0 < AC.scale d h :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.le_succ_of_le hd)) hh
  have wp : 0 < (AC.width d h : ℝ) := by unfold AC.width; positivity
  have hp : 0 ≤ cost := le_trans zero_le_one cost_ge
  have hharm : 0 ≤ harm (2*AC.width d h) := sum_nonneg fun _ _ => by positivity
  unfold AC.cutoff
  simp only [pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ wp.le
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc (1/128:ℝ)]
  exact mul_le_mul hc (gain_harm _) hharm (by positivity)

theorem gain_budget {d h l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) (hlh : l ≤ h) :
    AC.width d h ≤ AC.sharpCutoff d h l ∧
    2^32 * AC.width d h * l ≤ AC.sharpCutoff d h l - AC.width d h + 1 ∧
    (64*cost*harm (2*AC.width d h))^2 * (AC.width d h:ℝ) ≤
      (1/128:ℝ)^2 * (AC.sharpCutoff d h l:ℝ) := by
  have split : AC.sharpCutoff d h l = AC.cutoff d h 0 + 2^33 * AC.width d h * l := by
    simp only [AC.sharpCutoff, AC.cutoff, pow_zero, mul_one]
  have hbase : AC.cutoff d h 0 ≤ AC.sharpCutoff d h l := by
    rw [split]
    exact Nat.le_add_right _ _
  refine ⟨(cutoff_ge _ _ _).trans hbase, ?_, ?_⟩
  · have gap : AC.width d h + 2^32 * AC.width d h * l ≤ AC.sharpCutoff d h l := by
      rw [split]
      exact Nat.add_le_add (cutoff_ge _ _ _) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide)))
    omega
  · exact (base_fit hd (hl.trans hlh)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hbase) (by positivity))

#print axioms gain_budget

end CircuitTransfer
