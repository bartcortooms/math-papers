import WMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower tail bound for the number of retained coordinates of a fixed set. -/
namespace CircuitTransfer
open Finset Witness

private theorem mask_moment {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι) (p : ℝ) :
    (∑ S : Finset ι, mask p S * (1/2:ℝ)^(U ∩ S).card) = (1-p/2)^U.card := by
  let f (i : ι) (b : Bool) : ℝ := if i ∈ U ∧ b = true then 1/2 else 1
  have test (S : Finset ι) :
      (∏ i : ι, f i (decide (i ∈ S))) = (1/2:ℝ)^(U ∩ S).card := by
    rw [← prod_subset (subset_univ (U ∩ S)) (fun i _ hi => by simpa [f] using hi)]
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f, (mem_inter.mp hi).1, (mem_inter.mp hi).2]
  have avg (i : ι) : p * f i true + (1-p)*f i false = if i ∈ U then 1-p/2 else 1 := by
    by_cases h : i ∈ U <;> simp [f, h]
    ring
  have e := mask_mul p f
  simp_rw [test, avg] at e
  rw [← prod_subset (subset_univ U) (fun i _ hi => if_neg hi)] at e
  simpa using e

private theorem moment_bound (n D : ℕ) {p : ℝ} (hu : p ≤ 1)
    (hm : 4*((D:ℝ)+1) ≤ p*n) : (2:ℝ)^D * (1-p/2)^n ≤ 1/2 := by
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h₂ : 1-p/2 ≤ Real.exp (-p/2) := by linarith only [Real.add_one_le_exp (-p/2)]
  have hp : 0 ≤ 1-p/2 := by linarith only [hu]
  calc
    _ ≤ (Real.exp 1)^D * (Real.exp (-p/2))^n :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ _) (pow_le_pow_left₀ hp h₂ _)
        (pow_nonneg hp _) (by positivity)
    _ ≤ Real.exp (-1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hm, Nat.cast_nonneg (α := ℝ) D]
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h₁

/-- A set with expected live size at least 4(D+1) has more than D live bits
with probability at least one half. -/
theorem mask_half {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι) (D : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 4*((D:ℝ)+1) ≤ p*U.card) :
    (1/2:ℝ) ≤ ∑ S : Finset ι, if D < (U ∩ S).card then mask p S else 0 := by
  have point (S : Finset ι) : mask p S ≤
      (if D < (U ∩ S).card then mask p S else 0) +
      2^D * (mask p S * (1/2:ℝ)^(U ∩ S).card) := by
    have nn := mask_nn hp hu S
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [zero_add, mul_left_comm]
      apply le_mul_of_one_le_right nn
      have power := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num) (le_of_not_gt h)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left power (by positivity : 0 ≤ (2:ℝ)^D))
      rw [← mul_pow, show (2:ℝ) * (1/2) = 1 by norm_num, one_pow]
  have total := sum_le_sum (s := univ) (fun S _ => point S)
  rw [mask_total, sum_add_distrib, ← mul_sum, mask_moment] at total
  linarith only [total, moment_bound U.card D hu hm]

#print axioms mask_half

end CircuitTransfer
