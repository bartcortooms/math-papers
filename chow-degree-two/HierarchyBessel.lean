import HierarchyTarget
import Mathlib.Data.Fintype.BigOperators

/-! Bessel's inequality on the finite sign cube. -/
namespace Hierarchy
noncomputable section
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem orthogonal (S T : Finset ι) :
    moment (chi S) T = if S = T then 1 else 0 := by
  let u (A : Finset ι) (i : ι) (b : Bool) := if i ∈ A then bit b else 1
  have extend (A : Finset ι) (x : Cube ι) : chi A x = ∏ i, u A i (x i) := by
    rw [← prod_subset (subset_univ A) (fun i _ hi => by simp [u, hi])]
    exact prod_congr rfl fun i hi => by simp [u, hi]
  have hsum : (∑ x : Cube ι, chi S x * chi T x) =
      ∏ i, ∑ b : Bool, u S i b * u T i b := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => u S i b * u T i b)]
    exact sum_congr rfl fun x _ => by rw [extend, extend, prod_mul_distrib]
  rw [moment, avg, hsum]
  by_cases he : S = T
  · subst T
    have htwo (i : ι) : (∑ b : Bool, u S i b * u S i b) = 2 := by
      by_cases hi : i ∈ S <;> norm_num [Fintype.sum_bool, u, hi, bit]
    rw [if_pos rfl]
    simp only [htwo, prod_const, card_univ]
    have hn : (Fintype.card (Cube ι):ℝ) = 2^Fintype.card ι := by simp [Cube]
    rw [hn, div_self (by positivity)]
  · have diff : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! h
      exact he (Finset.ext h)
    obtain ⟨i, hi⟩ := diff
    have hz : (∑ b : Bool, u S i b * u T i b) = 0 := by
      by_cases hs : i ∈ S
      · have ht : i ∉ T := fun ht => hi (iff_of_true hs ht)
        simp [u, bit, hs, ht]
      · have ht : i ∈ T := by
          by_contra hn
          exact hi (iff_of_false hs hn)
        simp [u, bit, hs, ht]
    rw [prod_eq_zero (mem_univ i) hz, zero_div, if_neg he]

private theorem bessel (f : Cube ι → ℝ) :
    (∑ S : Finset ι, (moment f S)^2) ≤ avg (fun x => (f x)^2) := by
  let v (x : Cube ι) := ∑ S : Finset ι, moment f S * chi S x
  have pair (g : Cube ι → ℝ) :
      avg (fun x => g x * v x) = ∑ S : Finset ι, moment f S * moment g S := by
    unfold avg
    simp only [v, mul_sum]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun S _ => ?_
    simp only [moment, avg, sum_div, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have coeff (S : Finset ι) : moment v S = moment f S := by
    rw [moment, show (fun x => v x * chi S x) = (fun x => chi S x * v x) from
      funext fun _ => mul_comm _ _, pair]
    simp [orthogonal]
  have h : 0 ≤ avg (fun x => (f x)^2) - 2 * avg (fun x => f x * v x) +
      avg (fun x => v x * v x) := by
    unfold avg
    rw [← mul_div_assoc, ← sub_div, ← add_div, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine div_nonneg (sum_nonneg fun x _ => ?_) (Nat.cast_nonneg _)
    nlinarith only [sq_nonneg (f x - v x)]
  rw [pair, pair] at h
  simp only [coeff, ← sq] at h
  linarith only [h]

omit [Fintype ι] [DecidableEq ι] in
private theorem competitor {p D : Cube ι → ℝ} (h : Aligned p D) (x : Cube ι) :
    |label p x - D x| ≤ 1 := by
  obtain ⟨hb, ha⟩ := h x
  rw [abs_le] at hb
  by_cases hz : D x = 0
  · rw [hz, sub_zero, label]
    split <;> simp
  have hp := ha hz
  rw [label, abs_le]
  split
  · rename_i hneg
    have hd : D x < 0 := lt_of_not_ge fun hdx =>
      (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg hneg.le hdx)
    constructor <;> linarith
  · rename_i hpos
    have hd : 0 < D x := lt_of_not_ge fun hdx =>
      (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hpos) hdx)
    constructor <;> linarith

theorem conclude : Conclude := by
  intro d L N hw
  obtain ⟨ι, _, _, p, D, R, hp, ha, hr, hmass, hsmall⟩ := hw
  have hchow : chowSq d D ≤ (eps N)^2 := by
    calc
      _ ≤ ∑ S : Finset ι, (moment R S)^2 := by
        refine sum_le_sum fun S _ => ?_
        split
        · rename_i hs
          rw [hr.2 S hs]
        · exact sq_nonneg _
      _ ≤ avg (fun x => (R x)^2) := bessel R
      _ ≤ _ := by
        rw [avg, div_le_iff₀' (by positivity)]
        calc
          _ ≤ ∑ _x : Cube ι, (eps N)^2 := by
            refine sum_le_sum fun x _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((hsmall x).trans (half_le_self (by unfold eps; positivity))) _
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  refine ⟨ι, inferInstance, inferInstance, p, (fun x => label p x - D x),
    hp, competitor ha, ?_⟩
  simpa only [sub_sub_cancel, eps] using And.intro hmass (And.intro hr.1 hchow)

#print axioms conclude

end
end Hierarchy
