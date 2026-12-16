import FormulaGap

/-!
Condition a finite positive law on successful span, then pass from
sample labels to actual inputs without changing any event probabilities.
-/
namespace SharpSpan.Dyadic
open Finset
noncomputable section
open scoped Classical

/-- Conditioning on success increases an event's probability by at most
the total probability discarded. -/
theorem condition {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1) (f : I → ℝ) (bit : ∀ i, f i = 0 ∨ f i = 1) {e : ℝ}
    (small : e < 1) (miss : (∑ i, p i * (1 - f i)) ≤ e) :
    ∃ r : I → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧
      (∀ i, 0 < r i → f i = 1) ∧ ∀ P : I → Prop, prob r P ≤ prob p P + e := by
  let m := ∑ i, p i * f i
  have lost : 1 - m ≤ e := by
    simpa only [m,mul_sub,mul_one,sum_sub_distrib,one] using miss
  have pos : 0 < m := by linarith only [lost,small]
  have upper (i : I) : p i * f i ≤ p i := by
    rcases bit i with h | h <;> simp [h,hp i]
  have low : 0 ≤ 1 - m := sub_nonneg.mpr
    ((sum_le_sum (s := univ) (fun i _ => upper i)).trans_eq one)
  let r := fun i => p i * f i / m
  have nnr (i : I) : 0 ≤ r i := by
    apply div_nonneg _ pos.le
    rcases bit i with h | h <;> simp [h,hp i]
  have total : ∑ i, r i = 1 := by
    unfold r
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  refine ⟨r,nnr,total,?_,?_⟩
  · intro i hi
    exact (bit i).resolve_left fun h => by simp [r,h] at hi
  · intro P
    have atMost : prob r P ≤ 1 := by
      apply le_trans _ total.le
      apply sum_le_sum
      intro i _
      by_cases h : P i <;> simp [h,nnr i]
    have kept : m * prob r P ≤ prob p P := by
      rw [prob,prob,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases h : P i
      · rw [if_pos h,if_pos h]
        change m * (p i * f i / m) ≤ p i
        rw [mul_div_cancel₀ _ pos.ne']
        exact upper i
      · simp [h]
    linarith only [kept,lost,mul_le_mul_of_nonneg_left atMost low]

/-- Combine labels giving identical inputs. The resulting law is
supported on the same level set of f. -/
theorem push {I J : Type} [Fintype I] [Fintype J] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (ρ : I → J) (f : J → ℝ) (b : ℝ)
    (sup : ∀ i, 0 < p i → f (ρ i) = b) :
    ∃ r : J → ℝ, (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧ (∀ j, 0 < r j → f j = b) ∧
      ∀ P : J → Prop, prob r P = prob p (fun i => P (ρ i)) := by
  let r := fun j => ∑ i, if ρ i = j then p i else 0
  refine ⟨r,?_,?_,?_,?_⟩
  · intro j
    apply sum_nonneg
    intro i _
    by_cases h : ρ i = j <;> simp [h,hp i]
  · unfold r
    rw [sum_comm]
    simp [one]
  · intro j hj
    by_contra no
    have zero : r j = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases h : ρ i = j
      · rw [if_pos h]
        exact le_antisymm (le_of_not_gt (fun hi => no (h ▸ sup i hi))) (hp i)
      · exact if_neg h
    exact hj.ne' zero
  · intro P
    have fiber (j : J) : (if P j then r j else 0) =
        ∑ i, if ρ i = j then (if P (ρ i) then p i else 0) else 0 := by
      by_cases h : P j
      · rw [if_pos h]
        apply sum_congr rfl
        intro i _
        by_cases eq : ρ i = j <;> simp [eq,h]
      · rw [if_neg h]
        symm
        apply sum_eq_zero
        intro i _
        by_cases eq : ρ i = j <;> simp [eq,h]
    simp only [prob,fiber]
    rw [sum_comm]
    simp

#print axioms condition
#print axioms push

end
end SharpSpan.Dyadic
