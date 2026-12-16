import DLRow

/-! Weighted Fourier square sums at fixed union size. -/
namespace DL
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem group_mark_size (a : ℕ → ℝ) (f : Finset α → ℝ) (h : ℕ) :
    (∑ A : Finset α, (if A.card ≤ h then a A.card else 0) * f A) =
      ∑ i ∈ range (h+1), a i * ∑ A : Finset α, if A.card = i then f A else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := range (h+1))]
  apply sum_congr rfl
  intro A _
  simp [mul_ite, ite_mul]

/-- Sum the absolute weights against squared coefficients, using the
Fourier budget for each mark size only once, across all supports. -/
theorem weighted (P : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b : Bits α → ℝ) (d D w h : ℕ) (u z : ℝ) (hz : 0 < z)
    (hb : budget P p T b d D w u) :
    (∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α,
        if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
          (z^A.card / z^B.card) * (fc P p (masked T b A) S)^2 else 0
      else 0) ≤ (((D:ℝ)/z + w*(z+1))^h / (h.factorial : ℝ)) * u^2 := by
  let a := fun i : ℕ => ((D:ℝ)/z)^(h-i) / ((h-i).factorial : ℝ) * (z+1)^i
  let f := fun A S : Finset α => if d < S.card ∧ S.card ≤ D then
    (fc P p (masked T b A) S)^2 else 0
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  calc
    _ ≤ ∑ S : Finset α, ∑ A : Finset α,
          (if A.card ≤ h then a A.card else 0) * f A S := by
      apply sum_le_sum
      intro S _
      by_cases hs : d < S.card ∧ S.card ≤ D
      · rw [if_pos hs]
        apply sum_le_sum
        intro A _
        by_cases hA : A ⊆ S
        · have step := mul_le_mul_of_nonneg_right (row_bound S A h D hA hs.2 z hz)
            (sq_nonneg (fc P p (masked T b A) S))
          rw [sum_mul] at step
          simpa only [hA, true_and, f, if_pos hs, a, ite_mul, zero_mul] using step
        · simp only [hA, false_and, if_false, sum_const_zero, f, if_pos hs]
          exact mul_nonneg (by split; exact ha _; exact le_rfl) (sq_nonneg _)
      · simp [hs, f]
    _ = ∑ i ∈ range (h+1), a i * ∑ A : Finset α, if A.card = i then
          ∑ S : Finset α, f A S else 0 := by
      rw [sum_comm]
      simp only [← mul_sum]
      exact group_mark_size a (fun A => ∑ S : Finset α, f A S) h
    _ ≤ (∑ i ∈ range (h+1), a i * (w.choose i : ℝ)) * u^2 := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [mul_assoc (a i), mul_comm (w.choose i : ℝ)]
      exact mul_le_mul_of_nonneg_left (hb i) (ha i)
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_sum w h D z hz) (sq_nonneg u)

end DL
