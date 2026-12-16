import DLRow
import SmallBase

/-! Adapted from DLWeighted and DLPair to allow clipped arrays. Weighted Fourier square sums at fixed union size. -/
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
theorem weightedOf (a₀ : Finset α → Finset α → ℝ) (d D w h : ℕ) (u z : ℝ) (hz : 0 < z)
    (hb : budgetOf a₀ d D w u) :
    (∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α,
        if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
          (z^A.card / z^B.card) * (a₀ A S)^2 else 0
      else 0) ≤ (((D:ℝ)/z + w*(z+1))^h / (h.factorial : ℝ)) * u^2 := by
  let a := fun i : ℕ => ((D:ℝ)/z)^(h-i) / ((h-i).factorial : ℝ) * (z+1)^i
  let f := fun A S : Finset α => if d < S.card ∧ S.card ≤ D then
    (a₀ A S)^2 else 0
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
            (sq_nonneg (a₀ A S))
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

private theorem split_pair (n : ℕ) (r M x y u v : ℝ)
    (hr : |r| ≤ M) (hu : 0 < u) (hv : 0 < v) :
    |(-1:ℝ)^n * r * x * y| ≤
      M * (u/2) * (v * x^2) + M * (1/(2*u)) * (v⁻¹ * y^2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hr
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [mul_assoc]
  calc
    _ ≤ M * (|x| * |y|) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := by
      rw [mul_assoc M, mul_assoc M, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hM
      rw [← sq_abs x, ← sq_abs y]
      field_simp
      nlinarith only [sq_nonneg (u*v*|x| - |y|)]



theorem pairOf (a b : Finset α → Finset α → ℝ) (d D w h : ℕ) (u z : ℝ) (hz : 0 < z) (hu : 0 < u)
    (hb : budgetOf a d D w 1) (hc : budgetOf b d D w u)
    (φ : ℕ → ℝ) (M : ℝ) (hm : ∀ j, |diff φ h j| ≤ M) :
    |∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α,
        if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
          (-1:ℝ)^(A ∩ B).card * diff φ h S.card *
            a A S * b B S else 0
      else 0| ≤ M * ((((D:ℝ)/z + w*(z+1))^h) / (h.factorial : ℝ)) * u := by
  let cost := fun (g : Finset α → Finset α → ℝ) (S A B : Finset α) =>
    if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
      (z^A.card / z^B.card) * (g A S)^2 else 0
  let total := fun (g : Finset α → Finset α → ℝ) =>
    ∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α, cost g S A B else 0
  let C := ((D:ℝ)/z + w*(z+1))^h / (h.factorial : ℝ)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  calc
    _ ≤ M * (u/2) * total a + M * (1/(2*u)) * total b := by
      unfold total
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro S _
      by_cases hs : d < S.card ∧ S.card ≤ D
      · simp only [if_pos hs]
        rw [show (∑ A, ∑ B, cost b S A B) = ∑ B, ∑ A, cost b S A B from sum_comm,
            mul_sum, mul_sum, ← sum_add_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro A _
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro B _
        have swap : (B ⊆ S ∧ A ⊆ S ∧ (B ∪ A).card = h) ↔
            (A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h) := by
          rw [union_comm B]
          tauto
        unfold cost
        simp only [swap]
        split
        · have step := split_pair (A ∩ B).card _ M (a A S)
            (b B S) u (z^A.card / z^B.card) (hm S.card) hu (by positivity)
          rwa [inv_div] at step
        · simp
      · simp [hs]
    _ ≤ M * (u/2) * (C * 1^2) + M * (1/(2*u)) * (C * u^2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (weightedOf a d D w h 1 z hz hb) (by positivity))
        (mul_le_mul_of_nonneg_left (weightedOf b d D w h u z hz hc) (by positivity))
    _ = _ := by
      change _ = M*C*u
      field_simp
      ring

end DL
