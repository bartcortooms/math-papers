import Extraction
import WMon
import WMask

/-! Extract the marked Walsh coefficients pointwise. Averaging over the
auxiliary signs enforces the support condition before we average the mask. -/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ}

/-- Contribution of one coordinate after averaging the auxiliary sign.
The bit b records membership in the mask. -/
private def factor (A U : Finset ι) (t : ℝ) (i : ι) (b : Bool) : ℝ :=
  if i ∈ A then if i ∈ U ∧ b = true then 1/2 else 0
  else if i ∈ U ∧ b = true then t else 1

private theorem mon_coeff (R A U : Finset ι) (t : ℝ) :
    (∑ z, fair ι * mon R z t U * chi A z) =
      ∏ i, factor A U t i (decide (i ∈ R)) := by
  let m (i : ι) (b : Bool) := if i ∈ U then
    (if i ∈ R then t + sign b / 2 else 1) else 1
  let c (i : ι) (b : Bool) := if i ∈ A then sign b else 1
  let f (i : ι) (b : Bool) := (1/2 : ℝ) * m i b * c i b
  have hm (z : Bits ι) : mon R z t U = ∏ i, m i (z i) := by
    rw [← prod_subset (subset_univ U) (fun i _ hi => by simp [m,hi])]
    exact prod_congr rfl fun i hi => by simp [m,mix,hi]
  have hc (z : Bits ι) : chi A z = ∏ i, c i (z i) := by
    rw [← prod_subset (subset_univ A) (fun i _ hi => by simp [c,hi])]
    exact prod_congr rfl fun i hi => by simp [c,hi]
  calc
    _ = ∑ z : Bits ι, ∏ i, f i (z i) := by
      simp only [fair,hm,hc,f,prod_mul_distrib]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : ι => Bool) f).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      by_cases ha : i ∈ A <;> by_cases hu : i ∈ U <;> by_cases hr : i ∈ R <;>
        simp [f,m,c,sign,factor,ha,hu,hr] <;> ring

private theorem avg_factor (δ t : ℝ) (A U : Finset ι) :
    (∑ R : Finset ι, mask δ R * ∏ i, factor A U t i (decide (i ∈ R))) =
      if A ⊆ U then (δ/2)^A.card * (1-δ+δ*t)^(U.card-A.card) else 0 := by
  rw [mask_mul]
  split
  next h =>
    rw [← prod_subset (subset_univ U) (fun i _ hi => by
      simp [factor,hi,mt (@h i) hi]), ← prod_sdiff h, mul_comm]
    congr 1
    · rw [← prod_const]
      exact prod_congr rfl fun i hi => by simp [factor,hi,h hi]; ring
    · rw [← card_sdiff_of_subset h, ← prod_const]
      apply prod_congr rfl
      intro i hi
      obtain ⟨hu,ha⟩ := mem_sdiff.mp hi
      simp [factor,hu,ha]
      ring
  next h =>
    obtain ⟨i,ha,hu⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [factor,ha,hu])

private theorem part_coeff (G : Grid W) (k : ℕ) (g : Fn ι) (x : Bits ι) (R A : Finset ι) :
    Extraction.coeff (part G k g x R) A =
      ∑ U, hat g U * chi U x * ∑ s, G.wt k s *
        ∏ i, factor A U (G.node s) i (decide (i ∈ R)) := by
  change (∑ z, fair ι * part G k g x R z * chi A z) = _
  simp only [part_expansion,cm,← mon_coeff,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact sum_congr rfl fun z _ => by ring

private theorem avg_part_coeff (G : Grid W) (k : ℕ) (δ : ℝ) (g : Fn ι) (x : Bits ι)
    (A : Finset ι) :
    (∑ R, mask δ R * Extraction.coeff (part G k g x R) A) =
      (δ/2)^A.card * aux G k δ g x A := by
  calc
    _ = ∑ U, hat g U * chi U x * ∑ s, G.wt k s *
        ∑ R : Finset ι, mask δ R * ∏ i, factor A U (G.node s) i (decide (i ∈ R)) := by
      simp only [part_coeff,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      exact sum_congr rfl fun R _ => by ring
    _ = _ := by
      rw [aux,mul_sum (a := (δ/2)^A.card)]
      apply sum_congr rfl
      intro U _
      by_cases h : A ⊆ U
      · simp only [avg_factor,if_pos h,mul_sum]
        exact sum_congr rfl fun s _ => by ring
      · simp [avg_factor,h]

theorem aux_bound (G : Grid W) (k a : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (g : Fn ι) (x : Bits ι) :
    δ^a * (∑ A : Finset ι, if A.card = a then (aux G k δ g x A)^2 else 0) ≤
      4^a * B G k δ g x := by
  apply Extraction.estimate a δ (mask δ) (part G k g x) (aux G k δ g x) (mask_nn hd hu)
  · intro A ha
    rw [mask_subset,ha]
  · intro A _ R h
    obtain ⟨i,ha,hr⟩ := not_subset.mp h
    rw [part_coeff]
    apply sum_eq_zero
    intro U _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro s _
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [factor,ha,hr]))
  · intro A ha
    rw [avg_part_coeff,ha]

#print axioms aux_bound

end
end Witness
