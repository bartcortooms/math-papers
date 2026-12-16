import DMean

/-! A single head assignment has probability exactly 2^(-|H|). -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem cond_le (H : Finset ι) (f : Cube ι → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Cube ι) :
    cond H f x ≤ (2:ℝ)^H.card * avg f := by
  let factor (i : ι) (b : Bool) : ℝ := if i ∈ H then if b = x i then 2 else 0 else 1
  let c (y : Cube ι) := ∏ i, factor i (y i)
  have hc : avg c = 1 := by
    have hu (i : ι) : (∑ b : Bool, factor i b) = 2 := by
      by_cases hi : i ∈ H <;> cases h : x i <;> norm_num [factor, Fintype.sum_bool, hi, h]
    rw [avg, show (∑ y, c y) = ∏ i, ∑ b : Bool, factor i b from
      (Fintype.prod_sum (κ := fun _ : ι => Bool) factor).symm]
    have hn : (Fintype.card (Cube ι):ℝ) = 2^Fintype.card ι := by simp [Cube]
    simp only [hu, prod_const, card_univ, hn]
    exact div_self (by positivity)
  have he (y : Cube ι) :
      cond H f x * c y ≤ (2:ℝ)^H.card * cond H f y := by
    by_cases h : ∀ i ∈ H, y i = x i
    · have hxy : cond H f y = cond H f x := by
        have hmix (z : Cube ι) : mix H y z = mix H x z := by
          funext i
          by_cases hi : i ∈ H
          · simp [mix, hi, h i hi]
          · simp [mix, hi]
        simp only [cond, hmix]
      have hcy : c y = (2:ℝ)^H.card := by
        unfold c
        rw [← prod_subset (subset_univ H) (fun i _ hi => by simp [factor, hi])]
        exact (prod_congr rfl fun i hi => by simp [factor, hi, h i hi] :
          (∏ i ∈ H, factor i (y i)) = ∏ _i ∈ H, (2:ℝ)).trans (prod_const _)
      rw [hxy, hcy, mul_comm]
    · push_neg at h
      obtain ⟨i, hi, hne⟩ := h
      have hcy : c y = 0 := prod_eq_zero (mem_univ i) (by simp [factor, hi, hne])
      rw [hcy, mul_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg (sum_nonneg fun _ _ => hf _) (by positivity))
  have hr := avg_mono he
  rw [avg_scale, hc, mul_one, avg_scale, avg_cond] at hr
  exact hr

end
end Chow.Deg
