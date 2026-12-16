import ExpectedRate
import TransferFinite

/-! The integer cutoff in the bounded-independence statement pays the
harmonic factor and the constant in the finite transfer. -/
namespace CircuitTransfer
open Finset

private theorem harm_tail (m r : ℕ) (hr : r ≤ m+1) : harm (m+r) ≤ harm m + 1 := by
  unfold harm
  rw [sum_range_add]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i ∈ range r, (1:ℝ) / (m+1 : ℝ) := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show m+1 ≤ m+i+1 by omega)
    _ ≤ 1 := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one,
        div_le_one (by positivity)]
      exact_mod_cast hr

/-- Splitting at floor(n/2) leaves at most one unit in the upper half. -/
private theorem harm_log (n : ℕ) : harm n ≤ 1 + (Nat.log 2 n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2
    · rw [Nat.log_of_lt small]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [harm]
    have tail := harm_tail (n/2) (n-n/2) (by omega)
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at tail
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (by omega : 2 ≤ n), Nat.cast_add,
      Nat.cast_one, ← add_assoc]
    exact tail.trans (add_le_add_left (ih (n/2) (by omega)) 1)

private theorem cost_budget : 64 * cost ≤ (2:ℝ)^64 / 32 := by
  have h : (1/2:ℝ) ≤ Real.exp (-1/2) := by
    linarith only [Real.add_one_le_exp (-1/2)]
  have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 22
  rw [← Real.exp_nat_mul, show ((22:ℕ):ℝ)*(-1/2) = -11 by norm_num] at lower
  rw [cost, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [lower]

theorem cutoff_ge (d h l : ℕ) : AC.width d h ≤ AC.cutoff d h l := by
  unfold AC.cutoff
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem cutoff_fit {d h l : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) :
    (64*cost*harm (2*AC.width d h))^2 * (AC.width d h:ℝ) ≤
      (((1/2:ℝ)^l / 32)^2) * (AC.cutoff d h l:ℝ) := by
  have scale_pos : 0 < AC.scale d h :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.le_succ_of_le hd)) hh
  have wp : 0 < (AC.width d h : ℝ) := by unfold AC.width; positivity
  have hc : 0 ≤ cost := le_trans zero_le_one cost_ge
  have hharm : 0 ≤ harm (2*AC.width d h) := sum_nonneg fun _ _ => by positivity
  have cancel : (1/2:ℝ)^l * 2^l = 1 := by rw [← mul_pow]; norm_num
  have factor (u : ℝ) :
      (2:ℝ)^64 / 32 * u = (1/2)^l / 32 * (2^64 * 2^l * u) := by
    calc
      _ = (2:ℝ)^64 / 32 * u * ((1/2)^l * 2^l) := by rw [cancel, mul_one]
      _ = _ := by ring
  unfold AC.cutoff
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ wp.le
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul cost_budget (harm_log _) hharm (by positivity)).trans_eq (factor _)

#print axioms cutoff_ge
#print axioms cutoff_fit

end CircuitTransfer
