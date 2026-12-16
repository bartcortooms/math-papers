import GainDefs
import TransferCert
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-!
Switching for the first accepting child with a shifted output label.
Index a rule by a child and an input on which it accepts. Multiple rules
for one child may match, but they all force the same shifted output.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [LinearOrder I]

/-- Sort the indices by their child, breaking ties by any enumeration. -/
private theorem enumerate {X : Type} [Fintype X] (child : X → I) :
    ∃ e : Fin (Fintype.card X) ≃ X, Monotone (fun j => child (e j)) := by
  let idx := Fintype.equivFin X
  let key (a : X) := toLex (child a, idx a)
  have inj : Function.Injective key := by
    intro a b h
    exact idx.injective (congrArg (fun z => (ofLex z).2) h)
  letI : LinearOrder X := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq X rfl
  refine ⟨e.toEquiv, ?_⟩
  intro j k hj
  exact Prod.Lex.monotone_fst (key (e j)) (key (e k)) (e.monotone hj)

/-- Append the empty default. Retain the winning index, so the order
of different child blocks can be used after finding a match. -/
private theorem with_default {n w : ℕ} (vars : Fin n → Finset ι) (val : Fin n → Bits ι)
    (width : ∀ j, (vars j).card ≤ w) :
    ∃ R : DL.Rules ι (n+1) w,
      (∀ y (j : Fin n), (∀ i ∈ vars j, y i = val j i) → (R.win y).val ≤ j.val) ∧
      ∀ y (h : (R.win y).val < n), ∀ i ∈ vars ⟨(R.win y).val, h⟩,
        y i = val ⟨(R.win y).val, h⟩ i := by
  let V (j : Fin (n+1)) : Finset ι := if h : j.val < n then vars ⟨j.val,h⟩ else ∅
  let U (j : Fin (n+1)) : Bits ι :=
    if h : j.val < n then val ⟨j.val,h⟩ else fun _ => false
  let choices (y : Bits ι) :=
    univ.filter (fun j : Fin (n+1) => ∀ i ∈ V j, y i = U j i)
  have ne (y : Bits ι) : (choices y).Nonempty :=
    ⟨Fin.last n, by simp [choices, V]⟩
  let win (y : Bits ι) := (choices y).min' (ne y)
  have hit (y : Bits ι) : ∀ i ∈ V (win y), y i = U (win y) i :=
    (mem_filter.mp (min'_mem _ (ne y))).2
  have first (y : Bits ι) (j : Fin (n+1)) (h : ∀ i ∈ V j, y i = U j i) :
      win y ≤ j := min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)
  have width' (j : Fin (n+1)) : (V j).card ≤ w := by
    unfold V
    split
    · exact width _
    · simp
  refine ⟨⟨V,U,width',win,hit,first⟩, ?_, ?_⟩
  · intro y j hj
    exact Fin.le_iff_val_le_val.mp
      (first y j.castSucc (by simpa [V, U, j.isLt] using hj))
  · intro y h
    change (win y).val < n at h
    simpa [V, U, h] using hit y

variable [DecidableEq ι] [Fintype ι] [Fintype I]

private theorem ordered_switch {pick f g : I → Fn ι} {w : ℕ} (hw : 1 ≤ w)
    (hb : ∀ i x, pick i x = 0 ∨ pick i x = 1) (hf : ∀ i x, f i x = 0 ∨ f i x = 1)
    (hfirst : FirstPick pick f)
    (hc : ∀ i z, f i z = 1 → ∃ A : Finset ι, A.card ≤ w ∧
      ∀ y : Bits ι, (∀ a ∈ A, y a = z a) → f i y = 1 ∧ g i y = g i z) (t : ℕ) :
    risk (fun y => ∑ i, pick i y * g i y) t (1/(128*(w:ℝ))) ≤ 2*(1/2:ℝ)^t := by
  classical
  let X := {z : I × Bits ι // f z.1 z.2 = 1}
  let n := Fintype.card X
  obtain ⟨e, sorted⟩ := enumerate (fun z : X => z.val.1)
  let child (j : Fin n) := (e j).val.1
  let val (j : Fin n) := (e j).val.2
  have yes (j : Fin n) : f (child j) (val j) = 1 := (e j).property
  let vars (j : Fin n) := (hc (child j) (val j) (yes j)).choose
  have cert (j : Fin n) : (vars j).card ≤ w ∧
      ∀ y : Bits ι, (∀ a ∈ vars j, y a = val j a) →
        f (child j) y = 1 ∧ g (child j) y = g (child j) (val j) :=
    (hc (child j) (val j) (yes j)).choose_spec
  obtain ⟨R, first, hit⟩ := with_default vars val (fun j => (cert j).1)
  let label (r : Fin (n+1)) : ℝ :=
    if h : r.val < n then g (child ⟨r.val,h⟩) (val ⟨r.val,h⟩) else 0
  refine switching R hw label ?_ t
  intro y
  have candidate (i : I) (hi : f i y = 1) :
      ∃ j : Fin n, child j = i ∧ (R.win y).val ≤ j.val := by
    let j := e.symm ⟨(i,y),hi⟩
    refine ⟨j, by simp [child, j], first y j ?_⟩
    intro a _
    simp [val, j]
  change (∑ i, pick i y * g i y) = label (R.win y)
  by_cases win : (R.win y).val < n
  · let j : Fin n := ⟨(R.win y).val,win⟩
    obtain ⟨accept, force⟩ := (cert j).2 y (hit y win)
    have least (i : I) (hi : f i y = 1) : child j ≤ i := by
      obtain ⟨k, hk, le⟩ := candidate i hi
      exact (sorted (show j ≤ k from le)).trans_eq hk
    have selected : pick (child j) y = 1 :=
      (hfirst _ _).mpr ⟨accept, fun i h => (hf i y).resolve_right
        (fun hi => h.not_ge (least i hi))⟩
    rw [sum_eq_single_of_mem (child j) (mem_univ _)]
    · rw [selected, one_mul]
      simpa only [label, dif_pos win] using force
    · intro i _ ne
      have zero : pick i y = 0 := (hb i y).resolve_right (by
        intro h
        obtain ⟨yes_i, before⟩ := (hfirst i y).mp h
        have lt := lt_of_le_of_ne (least i yes_i) ne.symm
        exact zero_ne_one ((before (child j) lt).symm.trans accept))
      rw [zero, zero_mul]
  · unfold label
    rw [dif_neg win]
    apply sum_eq_zero
    intro i _
    have zero : pick i y = 0 := (hb i y).resolve_right (by
      intro hi
      obtain ⟨j, _, le⟩ := candidate i ((hfirst i y).mp hi).1
      exact win (lt_of_le_of_lt le j.isLt))
    rw [zero, zero_mul]

/-- Pair the accepting path at the input with the path followed by
the shifted evaluation. Both certificates concern the same free bits. -/
theorem chosen_switch [Nonempty I] {pick f : I → Fn ι} {w : ℕ} (hw : 1 ≤ w)
    (hb : ∀ i x, pick i x = 0 ∨ pick i x = 1) (hf : ∀ i x, f i x = 0 ∨ f i x = 1)
    (hfirst : FirstPick pick f) (v x : Bits ι) (S : Finset ι)
    (he : ∀ i, Easy (f i) x S w) (hev : ∀ i, Easy (fun z => f i (shift z v)) x S w)
    (t : ℕ) :
    risk (specialize (chosen pick f v) x S) t (1/(128*((2*w:ℕ):ℝ))) ≤ 2*(1/2:ℝ)^t := by
  apply ordered_switch (pick := fun i => specialize (pick i) x S)
    (f := fun i => specialize (f i) x S)
    (g := fun i => specialize (fun z => f i (shift z v)) x S) (w := 2*w)
    (by omega) (fun i y => hb i (splice x S y)) (fun i y => hf i (splice x S y))
    (fun i y => hfirst i (splice x S y)) _ t
  intro i z hz
  obtain ⟨A,hA,hforce⟩ := easy_cert (he i) 1 z hz
  obtain ⟨B,hB,hlabel⟩ := easy_cert (hev i) _ z rfl
  refine ⟨A ∪ B, (card_union_le _ _).trans (by omega), ?_⟩
  intro y hy
  exact ⟨hforce y (fun a ha => hy a (mem_union_left _ ha)),
    hlabel y (fun a ha => hy a (mem_union_right _ ha))⟩

#print axioms chosen_switch
end
end CircuitTransfer
