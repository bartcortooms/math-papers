import MultiDefs

/-!
Use the decision list of zero certificates with an empty default.
On a hard restriction its longest canonical scan supplies a long code.
-/
open private CircuitTransfer.Scan.depth CircuitTransfer.Scan.attained CircuitTransfer.Scan.tree from TransferSwitch
open private CircuitTransfer.list_of_terms from TransferCert
namespace CircuitTransfer
noncomputable section
open Finset Witness

private theorem hard_scan {ι : Type} [Fintype ι] [DecidableEq ι] {w m : ℕ}
    (hw : 1 ≤ w) {g : Fn ι} (R : DL.Rules ι m w) (label : Fin m → ℝ)
    (realize : ∀ x, g x = label (R.win x))
    (x : Bits ι) (S : Finset ι) (r : ℕ) (hard : ¬ Easy g x S r) :
    ∃ e t, DL.Switch.Enc R hw (Scan.restriction x S) e t ∧ r < t.length := by
  have lt : r < CircuitTransfer.Scan.depth R (Scan.restriction x S) :=
    lt_of_not_ge (fun h => hard (CircuitTransfer.Scan.tree R label realize x S r h))
  obtain ⟨e, t, enc, len⟩ := DL.Switch.exists_code R hw (CircuitTransfer.Scan.depth R)
    (fun s => (CircuitTransfer.Scan.attained R s).choose)
    (fun s h => by rw [CircuitTransfer.Scan.depth, dif_neg (by simp [h])])
    (fun s => (CircuitTransfer.Scan.attained R s).choose_spec) (Scan.restriction x S)
  exact ⟨e, t, enc, len.symm ▸ lt⟩

theorem segment {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}
    (hw : 1 ≤ w) {g : Fn ι} (hg : HasZero g w) :
    ∃ (m : ℕ) (R : DL.Rules ι m w), ∀ (x : Bits ι) (S : Finset ι) (r : ℕ),
      ¬ Easy g x S r → ∃ e t, DL.Switch.Enc R hw (Scan.restriction x S) e t ∧ r < t.length := by
  classical
  let X := {z : Bits ι // g z = 0}
  let n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let val (j : Fin n) : Bits ι := (e.symm j).val
  have hv (j : Fin n) : g (val j) = 0 := (e.symm j).property
  let vars (j : Fin n) := (hg.2 (val j) (hv j)).choose
  have cert (j : Fin n) : (vars j).card ≤ w ∧
      ∀ y : Bits ι, (∀ i ∈ vars j, y i = val j i) → g y = 0 :=
    (hg.2 (val j) (hv j)).choose_spec
  obtain ⟨R,hR⟩ := CircuitTransfer.list_of_terms vars val (fun j => (cert j).1)
  let label (j : Fin (n+1)) : ℝ := if j.val < n then 0 else 1
  have realize (x : Bits ι) : g x = label (R.win x) := by
    unfold label
    split
    next h =>
      obtain ⟨j,hj⟩ := (hR x).mp h
      exact (cert j).2 x hj
    next h =>
      apply (hg.1 x).resolve_left
      intro hx
      exact h ((hR x).mpr ⟨e ⟨x,hx⟩, fun i _ => by simp [val]⟩)
  exact ⟨n+1, R, hard_scan hw R label realize⟩

#print axioms segment
end
end CircuitTransfer
