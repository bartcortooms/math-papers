import SmallBase

/-! A bound for the cost of clipping the first coefficient array.
At fixed support S the only possible marks are subsets of S. -/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def piece (a b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ) (h : ℕ) (S : Finset α) : ℝ :=
  ∑ A : Finset α, ∑ B : Finset α, if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
    (-1:ℝ)^(A ∩ B).card * diff φ h S.card * a A S * b B S else 0

theorem piece_zero (a b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ) (S : Finset α) :
    piece a b φ 0 S = φ S.card * a ∅ S * b ∅ S := by
  have hz (A B : Finset α) : (A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = 0) ↔ A = ∅ ∧ B = ∅ := by
    simp only [card_eq_zero, union_eq_empty]
    exact ⟨fun h => h.2.2, fun ⟨h,k⟩ => by simp [h,k]⟩
  simp only [piece, hz, ite_and, sum_ite_irrel, sum_const_zero]
  simp [diff]

private theorem diff_abs (φ : ℕ → ℝ) (hp : ∀ j, |φ j| ≤ 1) (h j : ℕ) :
    |diff φ h j| ≤ (2:ℝ)^h := by
  induction h generalizing j with
  | zero => simpa [diff] using hp j
  | succ h ih =>
    rw [diff, pow_succ, mul_two]
    exact (abs_sub _ _).trans (add_le_add (ih _) (ih _))

omit [DecidableEq α] in
private theorem sum_subsets (S : Finset α) (D : ℕ) (hs : S.card ≤ D)
    (f : Finset α → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ A, ¬ A ⊆ S → f A = 0) (hf : ∀ A, |f A| ≤ c) :
    |∑ A, f A| ≤ 2^D * c := by
  rw [← sum_subset (subset_univ S.powerset) (fun A _ ha => h0 A (mt mem_powerset.mpr ha))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ S.powerset, c := sum_le_sum fun A _ => hf A
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset]
      push_cast
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hc

theorem piece_error (a a' b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ) (h D : ℕ)
    (S : Finset α) (t E : ℝ) (hs : S.card ≤ D) (hh : h ≤ D)
    (hp : ∀ j, |φ j| ≤ 1) (ha : ∀ A, |a A S - a' A S| ≤ t) (hb : ∀ B, |b B S| ≤ E) :
    |piece a b φ h S - piece a' b φ h S| ≤ (2:ℝ)^(3*D)*t*E := by
  have ht := (abs_nonneg _).trans (ha ∅)
  have hE := (abs_nonneg _).trans (hb ∅)
  have hd : |diff φ h S.card| ≤ (2:ℝ)^D :=
    (diff_abs φ hp h S.card).trans (pow_le_pow_right₀ (by norm_num) hh)
  rw [show (2:ℝ)^(3*D)*t*E = 2^D * (2^D * (2^D*t*E)) by
    rw [show 3*D = D+(D+D) by omega, pow_add, pow_add]; ring]
  simp only [piece, ← sum_sub_distrib]
  apply sum_subsets S D hs _ _ (by positivity)
  · intro A hA
    simp [hA]
  intro A
  apply sum_subsets S D hs _ _ (by positivity)
  · intro B hB
    simp [hB]
  intro B
  split
  · rw [← sub_mul, ← mul_sub]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (mul_le_mul hd (ha A) (abs_nonneg _) (by positivity))
      (hb B) (abs_nonneg _) (by positivity)
  · simp only [sub_zero, abs_zero]
    positivity

#print axioms piece_error
#print axioms piece_zero

end
end DL
