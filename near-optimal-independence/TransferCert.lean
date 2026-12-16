import TransferThin
import TransferSwitch

/-!
Certificates give a width bound for switching. The restriction need
only have short certificates for one of the two output values.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type}

def Certificates (f : Fn ι) (w : ℕ) (b : ℝ) : Prop :=
  ∀ x, f x = b → ∃ A : Finset ι, A.card ≤ w ∧
    ∀ y : Bits ι, (∀ j ∈ A, y j = x j) → f y = b

variable [DecidableEq ι]

/-- Take the queried coordinates on the path followed by an input.
The output label and the number of unqueried inputs are immaterial. -/
theorem easy_cert {f : Fn ι} {D : ℕ} {x : Bits ι} {S : Finset ι}
    (he : Easy f x S D) (b : ℝ) : Certificates (specialize f x S) D b := by
  induction he with
  | @leaf x S D h =>
    have eq (z : Bits ι) : specialize f x S z = f x :=
      h (splice x S z) (fun i hi => by simp [splice,hi])
    intro y hy
    exact ⟨∅, Nat.zero_le _, fun z _ => (eq z).trans ((eq y).symm.trans hy)⟩
  | @query x S D i hi _ ih =>
    have descend (z : Bits ι) (v : Bool) (hv : z i = v) :
        specialize f x S z = specialize f (setBit x i v) (S.erase i) z := by
      unfold specialize
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [splice, setBit, hi, hv]
      · simp [splice, setBit, hj]
    intro y hy
    obtain ⟨A,hA,hforce⟩ := ih (y i) y ((descend y _ rfl).symm.trans hy)
    refine ⟨insert i A, (card_insert_le i A).trans (Nat.add_le_add_right hA 1), ?_⟩
    intro z hz
    rw [descend z (y i) (hz i (mem_insert_self _ _))]
    exact hforce z (fun j hj => hz j (mem_insert_of_mem hj))

variable [Fintype ι]

/-- Append one empty rule, so even an empty family has a winner. -/
private theorem list_of_terms {n w : ℕ} (vars : Fin n → Finset ι)
    (val : Fin n → Bits ι) (width : ∀ j, (vars j).card ≤ w) :
    ∃ R : DL.Rules ι (n+1) w, ∀ x,
      (R.win x).val < n ↔ ∃ j, ∀ i ∈ vars j, x i = val j i := by
  let V (j : Fin (n+1)) : Finset ι := if h : j.val < n then vars ⟨j.val,h⟩ else ∅
  let U (j : Fin (n+1)) : Bits ι :=
    if h : j.val < n then val ⟨j.val,h⟩ else fun _ => false
  let choices (x : Bits ι) :=
    univ.filter (fun j : Fin (n+1) => ∀ i ∈ V j, x i = U j i)
  have ne (x : Bits ι) : (choices x).Nonempty :=
    ⟨Fin.last n, by simp [choices, V]⟩
  let win (x : Bits ι) := (choices x).min' (ne x)
  have hit (x : Bits ι) : ∀ i ∈ V (win x), x i = U (win x) i :=
    (mem_filter.mp (min'_mem _ (ne x))).2
  have first (x : Bits ι) (j : Fin (n+1)) (h : ∀ i ∈ V j, x i = U j i) :
      win x ≤ j := min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)
  have width' (j : Fin (n+1)) : (V j).card ≤ w := by
    unfold V
    split
    · exact width _
    · simp
  refine ⟨⟨V,U,width',win,hit,first⟩, ?_⟩
  intro x
  constructor
  · intro h
    change (win x).val < n at h
    exact ⟨⟨_,h⟩, by simpa [V,U,h] using hit x⟩
  · rintro ⟨j,hj⟩
    have h := first x j.castSucc (by simpa [V,U,j.isLt] using hj)
    exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) j.isLt

/-- Index one rule by each input of value b. All earlier matches
force b, and the empty default receives the other Boolean value. -/
theorem cert_switch {f : Fn ι} {w : ℕ} {b : ℝ}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hw : 1 ≤ w)
    (hc : Certificates f w b) (hb : b = 0 ∨ b = 1) (t : ℕ) :
    risk f t (1/(128*(w:ℝ))) ≤ 2*(1/2:ℝ)^t := by
  classical
  let X := {x : Bits ι // f x = b}
  let n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let val (j : Fin n) : Bits ι := (e.symm j).val
  have hv (j : Fin n) : f (val j) = b := (e.symm j).property
  let vars (j : Fin n) := (hc (val j) (hv j)).choose
  have spec (j : Fin n) : (vars j).card ≤ w ∧
      ∀ y : Bits ι, (∀ i ∈ vars j, y i = val j i) → f y = b :=
    (hc (val j) (hv j)).choose_spec
  obtain ⟨R,hR⟩ := list_of_terms vars val (fun j => (spec j).1)
  have match_value (x : Bits ι) : (R.win x).val < n ↔ f x = b := by
    rw [hR]
    constructor
    · rintro ⟨j,hj⟩
      exact (spec j).2 x hj
    · intro hx
      refine ⟨e ⟨x,hx⟩, ?_⟩
      intro i _
      simp [val]
  refine switching R hw (fun j => if j.val < n then b else 1-b) ?_ t
  intro x
  change f x = if (R.win x).val < n then b else 1-b
  by_cases h : (R.win x).val < n
  · rw [if_pos h]
    exact (match_value x).mp h
  · rw [if_neg h]
    have hn := mt (match_value x).mpr h
    rcases hb with rfl | rfl
    · rw [(hf x).resolve_left hn, sub_zero]
    · rw [(hf x).resolve_right hn, sub_self]

#print axioms easy_cert
#print axioms cert_switch

end
end CircuitTransfer
