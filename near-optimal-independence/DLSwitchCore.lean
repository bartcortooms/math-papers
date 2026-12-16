import DLTreeCore
import Mathlib.Data.Fintype.EquivFin

/-!
The switching-lemma injection. Replace queried stars with satisfying values
and store their positions, actual answers and batch-end flags. The records
are self-delimiting. Decoding recovers the first batch from the first
winning rule of the modified restriction and then restores the path answers.
-/
namespace DL.Switch
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

abbrev Code (w : ℕ) := List (Fin w × Bool × Bool)

def frame : List (Fin w × Bool) → Code w
  | [] => []
  | (i, b) :: xs => (i,b,xs.isEmpty) :: frame xs

@[simp] theorem frame_length (xs : List (Fin w × Bool)) :
    (frame xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨i,b⟩; simp [frame, ih]

theorem frame_split (xs ys : List (Fin w × Bool)) (a b : Code w)
    (hx : xs ≠ []) (hy : ys ≠ [])
    (he : frame xs ++ a = frame ys ++ b) : xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rcases x with ⟨i,u⟩
      rcases y with ⟨j,v⟩
      simp only [frame, List.cons_append, List.cons.injEq, Prod.mk.injEq] at he
      rcases he with ⟨⟨rfl,rfl,hem⟩,ht⟩
      by_cases h : xs = []
      · subst xs
        cases ys with
        | nil => exact ⟨rfl,ht⟩
        | cons z zs => simp at hem
      · have h' : ys ≠ [] := by
          intro h'
          subst ys
          cases xs <;> simp_all
        obtain ⟨rfl,hab⟩ := ih ys h h' ht
        exact ⟨rfl,hab⟩

/-- Number the variables of each rule separately. -/
def pos (R : Rules α m w) (hw : 1 ≤ w) (j : Fin m) (i : α) : Fin w :=
  if hi : i ∈ R.vars j then
    Fin.castLE (show Fintype.card ↥(R.vars j) ≤ w by simpa using R.width j)
      (Fintype.equivFin ↥(R.vars j) ⟨i,hi⟩)
  else ⟨0,hw⟩

omit [Fintype α] in
theorem pos_inj (R : Rules α m w) (hw : 1 ≤ w) (j : Fin m)
    {i k : α} (hi : i ∈ R.vars j) (hk : k ∈ R.vars j)
    (he : pos R hw j i = pos R hw j k) : i = k := by
  simp only [pos, dif_pos hi, dif_pos hk] at he
  have eq : Fintype.equivFin ↥(R.vars j) ⟨i,hi⟩ =
      Fintype.equivFin ↥(R.vars j) ⟨k,hk⟩ := Fin.ext (congrArg (fun x : Fin w => x.val) he)
  exact congrArg Subtype.val ((Fintype.equivFin _).injective eq)

def record (R : Rules α m w) (hw : 1 ≤ w) (r : Res α) (x : Bits α) :
    List (Fin w × Bool) :=
  (batch R r).toList.map fun i => (pos R hw (nextRule R r) i, x i)

@[simp] theorem rec_length (R : Rules α m w) (hw : 1 ≤ w) (r : Res α) (x : Bits α) :
    (record R hw r x).length = (batch R r).card := by simp [record]

theorem rec_ne (R : Rules α m w) (hw : 1 ≤ w) (r : Res α) (x : Bits α)
    (h : (batch R r).Nonempty) : record R hw r x ≠ [] := by
  intro he
  have hl := rec_length R hw r x
  rw [he, List.length_nil] at hl
  exact (card_pos.mpr h).ne' hl.symm

theorem rec_le (R : Rules α m w) (hw : 1 ≤ w) (r s : Res α) (x y : Bits α)
    (hn : nextRule R r = nextRule R s)
    (he : record R hw r x = record R hw s y) :
    ∀ i ∈ batch R r, i ∈ batch R s ∧ x i = y i := by
  intro i hi
  have hm : (pos R hw (nextRule R r) i, x i) ∈ record R hw s y := by
    rw [← he]
    exact List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩
  rw [record, ← hn] at hm
  obtain ⟨k,hk,hpair⟩ := List.mem_map.mp hm
  have hb := mem_toList.mp hk
  have ht := (mem_filter.mp hb).1
  rw [← hn] at ht
  have : k = i := pos_inj R hw _ ht (mem_filter.mp hi).1 (congrArg Prod.fst hpair)
  subst k
  exact ⟨hb,(congrArg Prod.snd hpair).symm⟩

inductive Enc (R : Rules α m w) (hw : 1 ≤ w) : Res α → Res α → Code w → Prop where
  | done (r : Res α) : Enc R hw r r []
  | step {r e : Res α} {t : Code w} (x : Bits α) (hn : (batch R r).Nonempty)
      (tail : Enc R hw (override r (batch R r) x) e t) :
      Enc R hw r (override e (batch R r) (R.val (nextRule R r)))
        (frame (record R hw r x) ++ t)

variable {R : Rules α m w} {hw : 1 ≤ w} {r e : Res α} {t : Code w}

theorem Enc.starSet (h : Enc R hw r e t) :
    ∃ S : Finset α, S.card = t.length ∧ (∀ i ∈ S, r i = none ∧ e i ≠ none) ∧
      (∀ i ∉ S, e i = r i) := by
  induction h with
  | done r => exact ⟨∅,rfl, by simp, fun _ _ => rfl⟩
  | @step r e t x hn h ih =>
    obtain ⟨S, hcard, hS, hO⟩ := ih
    have dis : Disjoint (batch R r) S := by
      apply disjoint_left.mpr
      intro i hi hs
      have hh := (hS i hs).1
      simp [override, hi] at hh
    refine ⟨batch R r ∪ S, ?_, ?_, ?_⟩
    · simp [card_union_of_disjoint dis, hcard]
    · intro i hi
      by_cases hb : i ∈ batch R r
      · exact ⟨(mem_filter.mp hb).2, by simp [override,hb]⟩
      · have hh := hS i ((mem_union.mp hi).resolve_left hb)
        simpa [override,hb] using hh
    · intro i hi
      have hb : i ∉ batch R r := fun ha => hi (mem_union_left _ ha)
      have hs : i ∉ S := fun ha => hi (mem_union_right _ ha)
      simpa [override,hb] using hO i hs

theorem Enc.fixes (h : Enc R hw r e t) : ∀ i, r i ≠ none → e i = r i := by
  obtain ⟨S,_,hs,ho⟩ := h.starSet
  exact fun i hi => ho i (fun h => hi (hs i h).1)

theorem Enc.stepRule {x : Bits α} (hn : (batch R r).Nonempty)
    (tail : Enc R hw (override r (batch R r) x) e t) :
    nextRule R (override e (batch R r) (R.val (nextRule R r))) = nextRule R r := by
  apply next_wins _ _ _ (Enc.step x hn tail).fixes
  intro i hi
  simp [override, hi]

/-- Recover the path answers on the current batch, even when they differ from
the satisfying values used to reveal its position. -/
theorem Enc.restore {x : Bits α} (tail : Enc R hw (override r (batch R r) x) e t) :
    ∀ i ∈ batch R r, e i = some (x i) := by
  intro i hi
  have hh := tail.fixes i (by simp [override,hi])
  simpa [override,hi] using hh

theorem Enc.unique {s f : Res α} {u : Code w}
    (h : Enc R hw r e t) (k : Enc R hw s f u)
    (he : e = f) (ht : t = u) : r = s := by
  induction h generalizing s f u with
  | done r =>
    cases k with
    | done s => exact he
    | @step s f u y hn tail =>
      have hl := congrArg List.length ht
      simp only [List.length_nil, List.length_append, frame_length, rec_length] at hl
      have := card_pos.mpr hn
      omega
  | @step r e t x hr tail ih =>
    cases k with
    | done s =>
      have hl := congrArg List.length ht
      simp only [List.length_nil, List.length_append, frame_length, rec_length] at hl
      have := card_pos.mpr hr
      omega
    | @step s f u y hs tail' =>
      have hnext : nextRule R r = nextRule R s := by
        rw [← tail.stepRule hr, he]
        exact tail'.stepRule hs
      obtain ⟨hrec,htu⟩ := frame_split _ _ _ _ (rec_ne R hw r x hr)
        (rec_ne R hw s y hs) ht
      have hxy := rec_le R hw r s x y hnext hrec
      have hyx := rec_le R hw s r y x hnext.symm hrec.symm
      have hb : batch R r = batch R s := Finset.ext fun i =>
        ⟨fun hi => (hxy i hi).1,fun hi => (hyx i hi).1⟩
      have hef : e = f := by
        funext i
        by_cases hi : i ∈ batch R r
        · rw [tail.restore i hi, tail'.restore i (hxy i hi).1, (hxy i hi).2]
        · simpa [override,← hb,hi] using congrFun he i
      have htail := ih tail' hef htu
      funext i
      by_cases hi : i ∈ batch R r
      · rw [batch_none R r i hi, batch_none R s i (hxy i hi).1]
      · simpa [override,← hb,hi] using congrFun htail i

theorem exists_code (R : Rules α m w) (hw : 1 ≤ w)
    (L : Res α → ℕ) (x : Res α → Bits α)
    (h0 : ∀ r, batch R r = ∅ → L r = 0)
    (hs : ∀ r, (batch R r).Nonempty →
      L r = (batch R r).card + L (override r (batch R r) (x r)))
    (r : Res α) : ∃ e t, Enc R hw r e t ∧ t.length = L r := by
  by_cases hn : (batch R r).Nonempty
  · have hlt : L (override r (batch R r) (x r)) < L r := by
      have hc := card_pos.mpr hn
      have := hs r hn
      omega
    obtain ⟨e,t,he,ht⟩ := exists_code R hw L x h0 hs (override r (batch R r) (x r))
    refine ⟨_,_,Enc.step (x r) hn he,?_⟩
    rw [List.length_append,frame_length,rec_length,ht,← hs r hn]
  · exact ⟨r,[],Enc.done r,(h0 r (not_nonempty_iff_eq_empty.mp hn)).symm⟩
termination_by L r

end
end DL.Switch
