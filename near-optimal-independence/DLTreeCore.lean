import DLBase
import Mathlib.Data.Finset.Max

/-! Earliest reachable rule and its batch of free variables. -/
namespace DL
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

def override (r : Res α) (A : Finset α) (x : Bits α) : Res α :=
  fun i => if i ∈ A then some (x i) else r i

private theorem next_exists (R : Rules α m w) (r : Res α) :
    ∃ x : Bits α, ∀ y, R.win (fill r x) ≤ R.win (fill r y) := by
  obtain ⟨x, _, hx⟩ := exists_min_image (univ : Finset (Bits α))
    (fun t => R.win (fill r t)) univ_nonempty
  exact ⟨x, fun y => hx y (mem_univ _)⟩

def nextRule (R : Rules α m w) (r : Res α) : Fin m :=
  R.win (fill r (next_exists R r).choose)

def batch (R : Rules α m w) (r : Res α) : Finset α :=
  (R.vars (nextRule R r)).filter fun i => r i = none

theorem nextRule_le (R : Rules α m w) (r : Res α) (x : Bits α) :
    nextRule R r ≤ R.win (fill r x) :=
  (next_exists R r).choose_spec x

theorem batch_none (R : Rules α m w) (r : Res α) (i : α) (hi : i ∈ batch R r) :
    r i = none :=
  (mem_filter.mp hi).2

/-- Satisfying the current batch in any further restriction forces the current rule.
No earlier winner remains possible, even after setting unrelated free variables. -/
theorem next_fill_wins (R : Rules α m w) (r e : Res α)
    (he : ∀ i, r i ≠ none → e i = r i)
    (hs : ∀ i ∈ batch R r, e i = some (R.val (nextRule R r) i)) (x : Bits α) :
    R.win (fill e x) = nextRule R r := by
  apply le_antisymm
  · apply R.first
    intro i hi
    by_cases h : r i = none
    · have h' := hs i (mem_filter.mpr ⟨hi,h⟩)
      simp [fill,h']
    · have h' : fill r (next_exists R r).choose i = R.val (nextRule R r) i :=
        R.hit _ i hi
      rw [← h']
      unfold fill
      rw [he i h]
      cases hi' : r i with
      | none => exact (h hi').elim
      | some b => rfl
  · have c : fill r (fill e x) = fill e x := by
      funext i
      by_cases h : r i = none
      · simp [fill,h]
      · simp only [fill, he i h]
        cases hi : r i with
        | none => exact (h hi).elim
        | some b => rfl
    simpa only [c] using nextRule_le R r (fill e x)

theorem next_wins (R : Rules α m w) (r e : Res α)
    (he : ∀ i, r i ≠ none → e i = r i)
    (hs : ∀ i ∈ batch R r, e i = some (R.val (nextRule R r) i)) :
    nextRule R e = nextRule R r :=
  next_fill_wins R r e he hs (next_exists R e).choose

theorem next_constant (R : Rules α m w) (r : Res α)
    (h : batch R r = ∅) (x : Bits α) : R.win (fill r x) = nextRule R r :=
  next_fill_wins R r r (fun _ _ => rfl) (by simp [h]) x

end
end DL
