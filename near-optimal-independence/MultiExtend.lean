import DLSwitchCore

/-!
Fixing stars left over after an encoding preserves every recorded batch.
The first reachable rule can only move later on an extension. If its
current batch is untouched, satisfying this batch still realizes it.
-/
namespace DL.Switch
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

private theorem next_mono (R : Rules α m w) {r s : Res α}
    (fixes : ∀ i, r i ≠ none → s i = r i) : nextRule R r ≤ nextRule R s := by
  have le (y : Bits α) : nextRule R r ≤ R.win (fill s y) := by
    have same : fill r (fill s y) = fill s y := by
      funext i
      by_cases h : r i = none
      · simp [fill, h]
      · simp only [fill, fixes i h]
        cases hi : r i with
        | none => exact (h hi).elim
        | some => rfl
    simpa only [same] using nextRule_le R r (fill s y)
  unfold nextRule
  exact le _

private theorem next_outside (R : Rules α m w) (r : Res α) (A : Finset α) (x : Bits α)
    (free : ∀ i ∈ A, r i = none) (away : ∀ i ∈ A, i ∉ batch R r) :
    nextRule R (override r A x) = nextRule R r := by
  have sub (i : α) (hi : r i ≠ none) : override r A x i = r i := by
    simp [override, show i ∉ A from fun h => hi (free i h)]
  let e := override (override r A x) (batch R r) (R.val (nextRule R r))
  have ext (i : α) (hi : override r A x i ≠ none) : e i = override r A x i := by
    have miss : i ∉ batch R r := by
      intro hb
      have ha : i ∉ A := fun h => away i h hb
      exact hi (by simp [override, ha, batch_none R r i hb])
    simp [e, override, miss]
  have realize : nextRule R e = nextRule R r := by
    apply next_wins
    · intro i hi
      have h := sub i hi
      exact (ext i (h ▸ hi)).trans h
    · intro i hi
      simp [e, override, hi]
  exact le_antisymm ((next_mono R ext).trans_eq realize) (next_mono R sub)

/-- Every assignment to stars of the final restriction can be imposed
on both ends of the encoding without changing its code. -/
theorem Enc.extend {R : Rules α m w} {hw : 1 ≤ w} {r e : Res α} {t : Code w}
    (h : Enc R hw r e t) (A : Finset α) (x : Bits α) (ho : ∀ i ∈ A, e i = none) :
    Enc R hw (override r A x) (override e A x) t := by
  induction h with
  | done r => exact .done _
  | @step r e t y hn tail ih =>
    have away (i : α) (hi : i ∈ A) : i ∉ batch R r := by
      intro hb
      have := ho i hi
      simp [override, hb] at this
    have free (i : α) (hi : i ∈ A) : r i = none := by
      by_contra hr
      exact hr (((Enc.step y hn tail).fixes i hr).symm.trans (ho i hi))
    have next := next_outside R r A x free away
    have same : batch R (override r A x) = batch R r := by
      ext i
      by_cases hi : i ∈ A
      · rw [iff_false_intro (away i hi)]
        simp [batch, override, hi]
      · simp [batch, next, override, hi]
    have swap (s : Res α) (z : Bits α) :
        override (override s A x) (batch R r) z = override (override s (batch R r) z) A x := by
      funext i
      by_cases hi : i ∈ A
      · simp [override, hi, away i hi]
      · simp [override, hi]
    have ht := ih (fun i hi => by simpa [override, away i hi] using ho i hi)
    rw [← swap, ← same] at ht
    have step := Enc.step y (show (batch R (override r A x)).Nonempty by rwa [same]) ht
    rw [same, next, swap] at step
    simpa only [record, same, next] using step

#print axioms Enc.extend
end DL.Switch
