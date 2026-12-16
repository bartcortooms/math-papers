import WDefs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rounding the number of restrictions and bounding the cost of k queries. -/
namespace Witness
open Finset
variable {k L : ℕ}

theorem hp_bounds (hk : 1 ≤ k) (hkl : k ≤ L) :
    1 ≤ hp L k ∧ hp L k ≤ L ∧ L ≤ k * hp L k ∧ k * hp L k ≤ 2*L := by
  have split : k * hp L k + (L+k-1) % k = L+k-1 := Nat.div_add_mod _ _
  have rem := Nat.mod_lt (L+k-1) hk
  have low : L ≤ k * hp L k := by omega
  refine ⟨?_, ?_, low, by omega⟩
  · by_contra h
    rw [show hp L k = 0 by omega, mul_zero] at low
    omega
  · by_contra h
    have big := Nat.mul_le_mul_left k (show L+1 ≤ hp L k by omega)
    rw [Nat.mul_add, Nat.mul_one] at big
    have lb : L ≤ k*L := by simpa using Nat.mul_le_mul_right L hk
    omega

private theorem binomial_term (D k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (D.choose k : ℝ) * x^k ≤ (x+1)^D := by
  by_cases h : k ≤ D
  · rw [add_pow, mul_comm]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun m => x^m * (D.choose m : ℝ))
      (fun m _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [Nat.choose_eq_zero_of_lt (by omega : D < k), Nat.cast_zero, zero_mul]
    positivity

/-- Weight the k-th binomial term by exp(c+1)^k. The whole expansion
costs at most exp(k), leaving exactly the claimed exponential decay. -/
theorem choose_exp (D k : ℕ) {s c : ℝ} (hs : 0 ≤ s)
    (hd : (D : ℝ)*s ≤ Real.exp (-(c+1)) * k) :
    (D.choose k : ℝ)*s^k ≤ Real.exp (-c * (k:ℝ)) := by
  let x := s * Real.exp (c+1)
  have hx : 0 ≤ x := by unfold x; positivity
  have bound : (D:ℝ) * x ≤ k := by
    have a := mul_le_mul_of_nonneg_right hd (Real.exp_pos (c+1)).le
    rw [mul_assoc, mul_right_comm (Real.exp (-(c+1))), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at a
    exact a
  apply le_of_mul_le_mul_right _ (pow_pos (Real.exp_pos (c+1)) k)
  calc
    _ = (D.choose k : ℝ) * x^k := by rw [mul_assoc, ← mul_pow]
    _ ≤ (x+1)^D := binomial_term D k hx
    _ ≤ Real.exp x ^ D := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
    _ ≤ Real.exp (k:ℝ) := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; exact bound
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

#print axioms hp_bounds
#print axioms choose_exp

end Witness
