import DLBase
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Powerset

/-! The two-witness Newton expansion. We first sum arbitrary functions
over subsets of a union. Each repeated coordinate has one contribution
from each side and a third of the opposite sign from choosing both. -/
namespace DL
open Finset
noncomputable section

variable {α : Type} [DecidableEq α]

/-- Pair the choices of the second subset which differ on a fixed
coordinate already selected on the first side. -/
private theorem cancel_overlap (A Y : Finset α) (F : Finset α → ℝ)
    (i : α) (ha : i ∈ A) (hy : i ∈ Y) :
    (∑ B ∈ Y.powerset, (-1 : ℝ) ^ (A ∩ B).card * F (A ∪ B)) = 0 := by
  conv_lhs => arg 1; rw [← insert_erase hy]
  rw [sum_powerset_insert (notMem_erase i Y), ← sum_add_distrib]
  apply sum_eq_zero
  intro B hB
  have hb : i ∉ B := notMem_mono (mem_powerset.mp hB) (notMem_erase i Y)
  have hi : i ∉ A ∩ B := fun h => hb (mem_inter.mp h).2
  rw [inter_insert_of_mem ha, card_insert_of_notMem hi, union_insert,
      insert_eq_of_mem (mem_union.mpr (Or.inl ha)), pow_succ]
  ring

/-- Inclusion-exclusion for overlapping subsets, with an arbitrary
function of their union. -/
theorem signed_union (X Y : Finset α) (F : Finset α → ℝ) :
    (∑ A ∈ X.powerset, ∑ B ∈ Y.powerset,
      (-1 : ℝ) ^ (A ∩ B).card * F (A ∪ B)) =
    ∑ C ∈ (X ∪ Y).powerset, F C := by
  induction X using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i X hi ih =>
    rw [sum_powerset_insert hi, ih, insert_union]
    by_cases hy : i ∈ Y
    · rw [insert_eq_of_mem (mem_union.mpr (Or.inr hy))]
      exact add_eq_left.mpr (sum_eq_zero fun A _ =>
        cancel_overlap (insert i A) Y F i (mem_insert_self _ _) hy)
    · have hxy : i ∉ X ∪ Y := by simp [hi, hy]
      rw [sum_powerset_insert hxy, ← ih (fun C => F (insert i C))]
      congr 1
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro B hB
      have hb := notMem_mono (mem_powerset.mp hB) hy
      rw [insert_inter_of_notMem hb, insert_union]

/-- Adding one protected coordinate replaces the value by the sum of
itself and its first difference, shifting the argument down by one. -/
theorem shift_sum (φ : ℕ → ℝ) (X : Finset α) (j : ℕ) :
    (∑ A ∈ X.powerset, diff φ A.card j) = φ (j-X.card) := by
  induction X using Finset.induction_on generalizing j with
  | empty => simp [diff]
  | @insert i X hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi,
        show j - (X.card + 1) = j - 1 - X.card by omega, ← ih]
    apply sum_congr rfl
    intro A hA
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hi), diff]
    ring

variable [Fintype α]

private theorem powerset_sum (X : Finset α) (F : Finset α → ℝ) :
    (∑ A ∈ X.powerset, F A) = ∑ A : Finset α, if A ⊆ X then F A else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp

/-- An expansion by the size of the union, with separate subset tests
against the two winning terms. -/
theorem newton_union (φ : ℕ → ℝ) (S X Y : Finset α) (w : ℕ)
    (hx : X.card ≤ w) (hy : Y.card ≤ w) :
    φ (S \ (X ∪ Y)).card =
    ∑ h ∈ range (2*w+1), ∑ A : Finset α, ∑ B : Finset α,
      if (A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h) ∧ A ⊆ X ∧ B ⊆ Y then
        (-1 : ℝ) ^ (A ∩ B).card * diff φ h S.card else 0 := by
  have hcard : (S \ (X ∪ Y)).card = S.card - (S ∩ (X ∪ Y)).card := by
    have := card_sdiff_add_card_inter S (X ∪ Y)
    omega
  rw [hcard, ← shift_sum φ (S ∩ (X ∪ Y)) S.card, inter_union_distrib_left,
      ← signed_union (S ∩ X) (S ∩ Y) (fun C => diff φ C.card S.card),
      powerset_sum, sum_comm (s := range (2*w+1))]
  apply sum_congr rfl
  intro A _
  rw [sum_comm (s := range (2*w+1)), powerset_sum]
  by_cases hA : A ⊆ S ∩ X
  · rw [if_pos hA]
    obtain ⟨has, hax⟩ := subset_inter_iff.mp hA
    apply sum_congr rfl
    intro B _
    by_cases hB : B ⊆ S ∩ Y
    · obtain ⟨hbs, hby⟩ := subset_inter_iff.mp hB
      have hmax : (A ∪ B).card < 2*w+1 := by
        have := card_union_le A B
        have := card_le_card hax
        have := card_le_card hby
        omega
      simp only [if_pos hB, has, hax, hbs, hby, true_and, and_true]
      rw [sum_ite_eq, if_pos (mem_range.mpr hmax)]
    · rw [if_neg hB]
      symm
      apply sum_eq_zero
      intro h _
      exact if_neg fun p => hB (subset_inter p.1.2.1 p.2.2)
  · rw [if_neg hA]
    symm
    apply sum_eq_zero
    intro B _
    apply sum_eq_zero
    intro h _
    exact if_neg fun p => hA (subset_inter p.1.1 p.2.1)

end
end DL
