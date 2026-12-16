import DLBatch
import Mathlib.Data.Finset.Lattice.Fold

/-! A canonical batch tree. The recursion decreases the number of free coordinates,
and its depth measures the longest path before any choices of rule outputs. -/
namespace DL
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

private def freeVars (r : Res α) := univ.filter fun i => r i = none

private theorem strict_batch (R : Rules α m w) (r : Res α) (x : Bits α)
    (h : (batch R r).Nonempty) :
    (freeVars (override r (batch R r) x)).card < (freeVars r).card := by
  apply card_lt_card
  constructor
  · intro i hi
    have e := (mem_filter.mp hi).2
    by_cases hm : i ∈ batch R r
    · simp [override, hm] at e
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [override, hm] using e⟩
  · obtain ⟨i,hi⟩ := h
    intro hs
    have e := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,batch_none R r i hi⟩))).2
    simp [override, hi] at e

private def depth (R : Rules α m w) (r : Res α) : ℕ :=
  if _h : (batch R r).Nonempty then
    (batch R r).card + univ.sup (fun x : Bits α => depth R (override r (batch R r) x))
  else 0
termination_by (freeVars r).card
decreasing_by exact strict_batch R r _ _h

private theorem depth_empty (R : Rules α m w) (r : Res α)
    (h : batch R r = ∅) : depth R r = 0 := by
  rw [depth, dif_neg (by simp [h])]

private theorem depth_attained (R : Rules α m w) (r : Res α) :
    ∃ x : Bits α, (batch R r).Nonempty →
      depth R r = (batch R r).card + depth R (override r (batch R r) x) := by
  obtain ⟨x, _, he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Bits α => depth R (override r (batch R r) x))
  refine ⟨x, fun h => ?_⟩
  rw [depth, dif_pos h, he]

private theorem depth_degree (R : Rules α m w) (r : Res α) :
    GoodDegree R r (depth R r) := by
  by_cases hn : (batch R r).Nonempty
  · rw [depth, dif_pos hn]
    apply degree_batch R _ _ _ (batch_none R r)
    intro x f S hS
    have hle : depth R (override r (batch R r) x) ≤
        univ.sup (fun y : Bits α => depth R (override r (batch R r) y)) :=
      Finset.le_sup (f := fun y : Bits α => depth R (override r (batch R r) y)) (mem_univ x)
    exact depth_degree R (override r (batch R r) x) f S (lt_of_le_of_lt hle hS)
  · have he := not_nonempty_iff_eq_empty.mp hn
    rw [depth_empty R r he]
    exact degree_const R r (nextRule R r) (next_constant R r he)
termination_by (freeVars r).card
decreasing_by exact strict_batch R r _ hn

/-- Each depth is realized by a sequence of full batches and bounds the
Walsh degree of every function of the selected rule. -/
theorem tree (R : Rules α m w) :
    ∃ (L : Res α → ℕ) (x : Res α → Bits α),
      (∀ r, GoodDegree R r (L r)) ∧ (∀ r, batch R r = ∅ → L r = 0) ∧
      ∀ r, (batch R r).Nonempty →
        L r = (batch R r).card + L (override r (batch R r) (x r)) :=
  ⟨depth R, fun r => (depth_attained R r).choose, depth_degree R, depth_empty R,
    fun r => (depth_attained R r).choose_spec⟩

#print axioms tree

end
end DL
