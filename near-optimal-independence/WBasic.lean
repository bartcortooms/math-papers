import WTree
import WMon
import WMask

/-! Pointwise bounds for the second moment. Only masks admitting no
decision tree of depth below k can contribute to a positive mode k. -/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W k : ℕ}

theorem B_nn (G : Grid W) (k : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (g : Fn ι) (x : Bits ι) :
    0 ≤ B G k δ g x :=
  sum_nonneg fun R _ => mul_nonneg (mask_nn hd hu R)
    (sum_nonneg fun _ _ => mul_nonneg (fair_nn ι) (sq_nonneg _))

private theorem avg_part_sq (G : Grid W) (hk : k ≤ W)
    {f : Fn ι} (hf : ∀ x, f x = 0 ∨ f x = 1) (x : Bits ι) (R : Finset ι) :
    (∑ z, fair ι * (part G k f x R z)^2) ≤ 4 := by
  have hb (z : Bits ι) : |part G k f x R z| ≤ 2 := by
    unfold part
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (ker_le G hk R z)
    apply sum_le_sum
    intro v _
    rcases hf (shift x v) with h | h <;> simp [h]
  calc
    _ ≤ ∑ _z : Bits ι, fair ι * 4 := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb z) 2).trans (by norm_num)
    _ = 4 := by rw [← sum_mul, fair_total, one_mul]

theorem B_le (G : Grid W) (hk : k ≤ W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    {f : Fn ι} (hf : ∀ x, f x = 0 ∨ f x = 1) (x : Bits ι) :
    B G k δ f x ≤ 4 := by
  calc
    _ ≤ ∑ R : Finset ι, mask δ R * 4 :=
      sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (avg_part_sq G hk hf x R)
        (mask_nn hd hu R)
    _ = 4 := by rw [← sum_mul, mask_total, one_mul]

theorem B_bad (van : GridVanish) (G : Grid W) (hk : k ≤ W) (hk1 : 1 ≤ k)
    {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    {f : Fn ι} (hf : ∀ x, f x = 0 ∨ f x = 1) (x : Bits ι) :
    B G k δ f x ≤ 4 * (∑ R, mask δ R * bad f (k-1) x R) := by
  rw [mul_comm, sum_mul]
  apply sum_le_sum
  intro R _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mask_nn hd hu R)
  by_cases h : Easy f x R (k-1)
  · simp [bad,h,part_zero van G hk h (by omega)]
  · simpa [bad,h] using avg_part_sq G hk hf x R

#print axioms B_nn
#print axioms B_le
#print axioms B_bad

end
end Witness
