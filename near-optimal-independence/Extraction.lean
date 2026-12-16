import ExpectedExtraction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A direct Walsh inversion and a support-sensitive square estimate.
Completing the square on the event A ⊆ R avoids division by its mass. -/
namespace Extraction
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem kernel (y z : α → Bool) :
    mass α * (∑ A : Finset α, character A y * character A z) =
      if y = z then 1 else 0 := by
  let g (i : α) := (if y i then (1:ℝ) else -1) * (if z i then (1:ℝ) else -1)
  have h : (∑ A : Finset α, character A y * character A z) = ∏ i, (1 + g i) := by
    rw [prod_one_add, powerset_univ]
    simp only [g, prod_mul_distrib, character]
  rw [h, mass, ← prod_mul_distrib]
  split
  next hy =>
    subst z
    apply prod_eq_one
    intro i _
    cases hi : y i <;> norm_num [g, hi]
  next hn =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    apply prod_eq_zero (mem_univ i)
    cases hy : y i <;> cases hz : z i <;> simp [hy, hz] at hi <;> norm_num [g, hy, hz]

private theorem inversion (f : (α → Bool) → ℝ) (z : α → Bool) :
    (∑ A, coeff f A * character A z) = f z := by
  calc
    _ = ∑ y, f y * (mass α * ∑ A, character A y * character A z) := by
      simp only [coeff, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro A _
      ring
    _ = f z := by simp [kernel]

private theorem parseval (f : (α → Bool) → ℝ) :
    (∑ A, (coeff f A)^2) = ∑ z, mass α * (f z)^2 := by
  calc
    _ = ∑ A, coeff f A * ∑ z, mass α * f z * character A z := by
      simp only [coeff, sq]
    _ = ∑ z, mass α * f z * ∑ A, coeff f A * character A z := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro A _
      ring
    _ = _ := by simp only [inversion, mul_assoc, sq]

private theorem supported {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (μ f : I → ℝ) (a : ℕ) (δ c : ℝ) (hn : ∀ i, 0 ≤ μ i)
    (he : (∑ i, if p i then μ i else 0) = δ^a) (hz : ∀ i, ¬ p i → f i = 0)
    (hc : (δ/2)^a * c = ∑ i, μ i * f i) :
    δ^a * c^2 ≤ 4^a * ∑ i, μ i * (f i)^2 := by
  have h : (∑ i, ((2*c)*((2:ℝ)^a*(μ i * f i)) - (if p i then μ i else 0)*c^2)) ≤
      ∑ i, 4^a * (μ i * (f i)^2) := by
    apply sum_le_sum
    intro i _
    by_cases hp : p i
    · rw [if_pos hp, show (4:ℝ)^a = ((2:ℝ)^a)^2 by rw [sq, ← mul_pow]; norm_num]
      nlinarith only [mul_nonneg (hn i) (sq_nonneg ((2:ℝ)^a * f i - c))]
    · simp [hp, hz _ hp]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum, he, ← hc,
    ← mul_assoc ((2:ℝ)^a), ← mul_pow, show 2*(δ/2) = δ by ring] at h
  linarith only [h]

theorem estimate : Estimate := by
  intro α inst dec a δ μ H c hn he hz hc
  let L := (univ : Finset (Finset α)).filter fun A => A.card = a
  rw [← sum_filter, mul_sum]
  calc
    _ ≤ ∑ A ∈ L, 4^a * ∑ R, μ R * (coeff (H R) A)^2 := by
      apply sum_le_sum
      intro A hA
      have ha := (mem_filter.mp hA).2
      exact supported (fun R => A ⊆ R) μ (fun R => coeff (H R) A) a δ (c A)
        hn (he A ha) (hz A ha) (hc A ha)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      apply sum_le_sum
      intro R _
      rw [← mul_sum, ← parseval]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _)) (hn R)

#print axioms estimate

end
end Extraction
