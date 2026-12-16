import ExpectedCommute
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Ring

/-! The commutator separates into two finite sums. Powerset expansion
first shifts by +1 on U, then by −2 on its overlap with S. -/

namespace PathShift
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

private theorem shift_sum (h : ℤ) (φ : ℤ → ℝ) (T : Finset α) (j : ℤ) :
    (∑ A ∈ T.powerset, diff h φ A.card j) = φ (j + T.card * h) := by
  induction T using Finset.induction_on generalizing j with
  | empty => simp [diff]
  | @insert i T hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi,
        show j + ((T.card+1:ℕ):ℤ) * h = j+h+T.card*h by push_cast; ring, ← ih]
    apply sum_congr rfl
    intro A hA
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hi), diff]
    ring

theorem scalar : Scalar := by
  intro α inst φ S U
  have hc : (((S ∪ U) \ (S ∩ U)).card : ℤ) =
      (S.card : ℤ) + (S ∩ U).card * (-2) + U.card * 1 := by
    have hu := card_union_add_card_inter S U
    have ht := card_sdiff_add_card_inter (S ∪ U) (S ∩ U)
    rw [inter_eq_right.mpr (show S ∩ U ⊆ S ∪ U from
      inter_subset_left.trans subset_union_left)] at ht
    omega
  rw [hc, ← shift_sum 1 φ U]
  simp_rw [← shift_sum (-2) _ (S ∩ U)]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  simpa only [nsmul_eq_mul, mixed] using
    sum_powerset_apply_card (x := U) (fun b => mixed φ A.card b S.card)

variable [Fintype α]

private theorem fixed_width (φ : ℤ → ℝ) (W : ℕ) (S U : Finset α) (hu : U.card ≤ W) :
    φ ((S ∪ U) \ (S ∩ U)).card =
      ∑ A : Finset α, ∑ b ∈ range (W + 1),
        if A ⊆ U ∧ A ⊆ S then (U.card.choose b : ℝ) * mixed φ A.card b S.card
        else 0 := by
  have ht : (S ∩ U).powerset =
      (univ : Finset (Finset α)).filter fun A => A ⊆ U ∧ A ⊆ S := by
    ext A
    simp [subset_inter_iff, and_comm]
  rw [scalar φ S U, ht, sum_filter]
  apply sum_congr rfl
  intro A _
  split
  next =>
    apply sum_subset (range_mono (Nat.succ_le_succ hu))
    intro b _ hb
    rw [Nat.choose_eq_zero_of_lt (by simp at hb; omega), Nat.cast_zero, zero_mul]
  next => simp

private theorem subtract_origin (φ : ℤ → ℝ) (W : ℕ) (S U : Finset α)
    (hu : U.card ≤ W) :
    φ ((S ∪ U) \ (S ∩ U)).card - φ S.card =
      ∑ A : Finset α, ∑ b ∈ range (W + 1),
        if A ⊆ U ∧ A ⊆ S ∧ 0 < A.card + b then
          (U.card.choose b : ℝ) * mixed φ A.card b S.card else 0 := by
  have ht : φ S.card = ∑ A : Finset α, ∑ b ∈ range (W + 1),
      if A = ∅ ∧ b = 0 then φ S.card else 0 := by
    simp [ite_and, sum_ite_irrel]
  rw [fixed_width φ W S U hu, ht, ← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : 0 < A.card + b
  · have ne : ¬ (A = ∅ ∧ b = 0) := by rintro ⟨rfl,rfl⟩; simp at h
    simp only [if_neg ne, sub_zero, h, and_true]
  · have ha : A = ∅ := card_eq_zero.mp (by omega)
    have hb : b = 0 := by omega
    subst A b
    simp [mixed, diff]

omit [DecidableEq α] [Fintype α] in
private theorem swap {I : Type} [Fintype I] (z : I → I → I → ℕ → ℝ) (B : Finset ℕ) :
    (∑ s, ∑ u, ∑ a, ∑ b ∈ B, z s u a b) =
      ∑ a, ∑ b ∈ B, ∑ u, ∑ s, z s u a b := by
  have hs (s : I) :
      (∑ u, ∑ a, ∑ b ∈ B, z s u a b) = ∑ a, ∑ b ∈ B, ∑ u, z s u a b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grouped : Grouped := by
  intro α hα inst φ W x y hx
  let z (S U A : Finset α) (b : ℕ) :=
    y S * (x U * (if A ⊆ U ∧ A ⊆ S ∧ 0 < A.card + b then
      (U.card.choose b : ℝ) * mixed φ A.card b S.card else 0))
  trans ∑ S, ∑ U, ∑ A, ∑ b ∈ range (W + 1), z S U A b
  · apply sum_congr rfl
    intro S _
    rw [mul_sum]
    apply sum_congr rfl
    intro U _
    rcases le_or_gt U.card W with h|h
    · rw [subtract_origin φ W S U h]
      simp only [z, mul_sum]
    · simp [hx U h, z]
  rw [swap z]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro b _
  unfold marked
  rw [sum_mul]
  apply sum_congr rfl
  intro U _
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases h : A ⊆ U <;> simp only [z, h, true_and, false_and, if_true, if_false,
    mul_zero, zero_mul]
  split <;> ring

#print axioms scalar
#print axioms grouped

end
end PathShift
