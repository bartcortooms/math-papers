import DLWeighted

/-! Weighted Cauchy estimate for a fixed union size. The two budgets
are balanced by u, and interchanging the marks inverts the weight. -/
namespace DL
open Finset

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

variable {α : Type} [Fintype α] [DecidableEq α]

theorem pair_bound (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (d D w h : ℕ) (u z : ℝ) (hz : 0 < z) (hu : 0 < u)
    (hb : budget P p T b d D w 1) (hc : budget Q p T c d D w u)
    (φ : ℕ → ℝ) (M : ℝ) (hm : ∀ j, |diff φ h j| ≤ M) :
    |∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α,
        if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
          (-1:ℝ)^(A ∩ B).card * diff φ h S.card *
            fc P p (masked T b A) S * fc Q p (masked T c B) S else 0
      else 0| ≤ M * ((((D:ℝ)/z + w*(z+1))^h) / (h.factorial : ℝ)) * u := by
  let cost := fun (μ f : Bits α → ℝ) (S A B : Finset α) =>
    if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
      (z^A.card / z^B.card) * (fc μ p (masked T f A) S)^2 else 0
  let total := fun (μ f : Bits α → ℝ) =>
    ∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      ∑ A : Finset α, ∑ B : Finset α, cost μ f S A B else 0
  let C := ((D:ℝ)/z + w*(z+1))^h / (h.factorial : ℝ)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  calc
    _ ≤ M * (u/2) * total P b + M * (1/(2*u)) * total Q c := by
      unfold total
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro S _
      by_cases hs : d < S.card ∧ S.card ≤ D
      · simp only [if_pos hs]
        rw [show (∑ A, ∑ B, cost Q c S A B) = ∑ B, ∑ A, cost Q c S A B from sum_comm,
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
        · have step := split_pair (A ∩ B).card _ M (fc P p (masked T b A) S)
            (fc Q p (masked T c B) S) u (z^A.card / z^B.card) (hm S.card) hu (by positivity)
          rwa [inv_div] at step
        · simp
      · simp [hs]
    _ ≤ M * (u/2) * (C * 1^2) + M * (1/(2*u)) * (C * u^2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (weighted P p T b d D w h 1 z hz hb) (by positivity))
        (mul_le_mul_of_nonneg_left (weighted Q p T c d D w h u z hz hc) (by positivity))
    _ = _ := by
      change _ = M*C*u
      field_simp
      ring

end DL
