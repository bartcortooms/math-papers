import TransferBinomial
import TransferTail
import TransferThin
import TransferForm

/-! From the risk of exceeding decision-tree depth D under a random
restriction to a bound on the Fourier mass of an entire level. -/
namespace CircuitTransfer
open Finset Witness

/-- Every support on level W retains more than D free coordinates
with probability at least one half. -/
theorem level_mass {ι : Type} [Fintype ι] [DecidableEq ι] {W D : ℕ} {p : ℝ}
    (f : Fn ι) (hf : ∀ x, f x = 0 ∨ f x = 1) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : 4*((D:ℝ)+1) ≤ p*W) :
    (∑ S : Finset ι, if S.card = W then (hat f S)^2 else 0) ≤ 2 * risk f D p := by
  have half : (∑ S : Finset ι, if S.card = W then (hat f S)^2 else 0) * (1/2) ≤
      risk f D p := by
    rw [sum_mul]
    apply le_trans _ (restriction_mass f hf D hp hu)
    apply sum_le_sum
    intro S _
    by_cases size : S.card = W
    · rw [if_pos size]
      exact mul_le_mul_of_nonneg_left (mask_half S D hp hu (by rw [size]; exact hm))
        (sq_nonneg _)
    · rw [if_neg size, zero_mul]
      apply mul_nonneg (sq_nonneg _)
      apply sum_nonneg
      intro T _
      split
      · exact mask_nn hp hu T
      · exact le_rfl
  linarith only [half]

/-- The geometric restriction error absorbs both the depth factor and
the terminal count at the given scales. -/
theorem risk_small {L d n : ℕ} (hl : 1 ≤ L) (hd : (d:ℝ) ≤ Real.exp L)
    (hn : (n:ℝ) ≤ Real.exp (2*L)) :
    (d:ℝ) * n * (2*(1/2:ℝ)^(2048*L)) ≤ Real.exp (-800*(L:ℝ)) := by
  have low : (1:ℝ) ≤ L := by exact_mod_cast hl
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have half : (1/2:ℝ) ≤ Real.exp (-1/2) := by linarith only [Real.add_one_le_exp (-1/2)]
  calc
    _ ≤ Real.exp L * Real.exp (2*L) * (Real.exp 1 * (Real.exp (-1/2))^(2048*L)) :=
      mul_le_mul (mul_le_mul hd hn (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul two (pow_le_pow_left₀ (by norm_num) half _) (by positivity)
          (Real.exp_pos _).le) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith only [low]

#print axioms level_mass
#print axioms risk_small

end CircuitTransfer
