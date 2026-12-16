import DLNewton

/-! Separate the two samples at a single Fourier support using the
signed union expansion. The resulting identity is algebraic, so the
weights need no positivity or normalization. -/
namespace DL
open Finset
noncomputable section

private theorem pull_sum {X Y Z : Type} [Fintype X] [Fintype Y]
    (s : Finset Z) (f : X → Y → Z → ℝ) :
    (∑ x, ∑ y, ∑ z ∈ s, f x y z) = ∑ z ∈ s, ∑ x, ∑ y, f x y z := by
  calc
    _ = ∑ x, ∑ z ∈ s, ∑ y, f x y z := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

variable {α : Type} [Fintype α] [DecidableEq α]

theorem expand_one (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (w : ℕ) (hT : ∀ x, (T x).card ≤ w)
    (φ : ℕ → ℝ) (S : Finset α) :
    (∑ x, ∑ y, P x * Q y * b x * c y *
      (φ (S \ (T x ∪ T y)).card * char p S x * char p S y)) =
    ∑ h ∈ range (2*w+1), ∑ A : Finset α, ∑ B : Finset α,
      if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
        (-1 : ℝ) ^ (A ∩ B).card * diff φ h S.card *
        fc P p (masked T b A) S * fc Q p (masked T c B) S else 0 := by
  simp only [fun x y => newton_union φ S (T x) (T y) w (hT x) (hT y),
    sum_mul, mul_sum]
  rw [pull_sum]
  apply sum_congr rfl
  intro h _
  rw [pull_sum]
  apply sum_congr rfl
  intro A _
  rw [pull_sum]
  apply sum_congr rfl
  intro B _
  by_cases hc : A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h
  · rw [if_pos hc]
    unfold fc
    conv_rhs => lhs; rw [mul_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases ha : A ⊆ T x <;> by_cases hb : B ⊆ T y <;>
      simp [hc, masked, ha, hb]
    ring
  · simp [hc]

end
end DL
