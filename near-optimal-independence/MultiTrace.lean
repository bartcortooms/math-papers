import MultiExtend
import MultiPack

/-! Earlier segments are decoded with all later substitutions in place. -/
namespace CircuitTransfer.Multi
noncomputable section
open DL DL.Switch Finset
variable {α I : Type} [Fintype α] [DecidableEq α] [Fintype I] {m : I → ℕ} {w : ℕ}

def blank (e : Res α) (A : Finset α) : Res α :=
  fun i => if i ∈ A then none else e i

def replies (A : Finset α) (x : Bits α) := A.toList.map x

omit [Fintype α] [DecidableEq α] in
@[simp] theorem replies_length (A : Finset α) (x : Bits α) :
    (replies A x).length = A.card := by simp [replies]

/-- At the head, A is the set to restore to stars. For decoding the
tail the same A is set to the actual answers in both restrictions. -/
inductive Trace (R : ∀ i, Rules α (m i) w) (hw : 1 ≤ w) :
    Res α → Res α → Code (8*w) → Prop where
  | done (r : Res α) : Trace R hw r r []
  | cons {r z : Res α} {t : Code w} {u : Code (8*w)}
      (i : I) (A : Finset α) (x : Bits α)
      (pos : 0 < t.length) (fit : Fintype.card I ≤ 2^t.length) (len : A.card = t.length)
      (changed : ∀ j ∈ A, r j = none ∧ z j ≠ none)
      (head : Enc (R i) hw (blank z A) z t)
      (tail : Trace R hw (override r A x) (override z A x) u) :
      Trace R hw r z (pack i t (replies A x) ++ u)

variable {R : ∀ i, Rules α (m i) w} {hw : 1 ≤ w} {r z : Res α} {u : Code (8*w)}

theorem Trace.stars (h : Trace R hw r z u) :
    ∃ B : Finset α, B.card = u.length ∧ (∀ j ∈ B, r j = none ∧ z j ≠ none) ∧
        ∀ j ∉ B, z j = r j := by
  induction h with
  | done r => exact ⟨∅,rfl,by simp,fun _ _ => rfl⟩
  | @cons r z t u i A x pos fit len changed head tail ih =>
    obtain ⟨B,hB,hfix,hout⟩ := ih
    have away (j) (hj : j ∈ B) : j ∉ A := by
      intro ha
      have hh := (hfix j hj).1
      simp [override,ha] at hh
    have dis : Disjoint A B := disjoint_left.mpr fun j ha hb => away j hb ha
    refine ⟨A ∪ B, ?_, ?_, ?_⟩
    · simp [card_union_of_disjoint dis,len,hB]
    · intro j hj
      by_cases ha : j ∈ A
      · exact changed j ha
      · simpa only [override,if_neg ha] using hfix j ((mem_union.mp hj).resolve_left ha)
    · intro j hj
      simp only [mem_union,not_or] at hj
      simpa only [override,if_neg hj.1] using hout j hj.2

omit [Fintype α] [DecidableEq α] in
private theorem reply_eq {A : Finset α} {x y : Bits α} (e : replies A x = replies A y) :
    ∀ j ∈ A, x j = y j := by
  intro j hj
  exact List.map_inj_left.mp e j (mem_toList.mpr hj)

theorem Trace.unique {s f : Res α} {v : Code (8*w)}
    (h : Trace R hw r z u) (k : Trace R hw s f v)
    (he : z = f) (ht : u = v) : r = s := by
  induction h generalizing s f v with
  | done r =>
    cases k with
    | done => exact he
    | cons i A y pos =>
      have len := congrArg List.length ht
      simp only [List.length_nil,List.length_append,pack_length] at len
      omega
  | @cons r z t u i A x pos fit len changed head tail ih =>
    cases k with
    | done =>
      have hh := congrArg List.length ht
      simp only [List.length_nil,List.length_append,pack_length] at hh
      omega
    | @cons s f t' v j B y pos' fit' len' changed' head' tail' =>
      obtain ⟨rfl,rfl,answers,rfl⟩ := pack_split pos pos' (by simp [len])
        (by simp [len']) fit fit' ht
      subst f
      have hb := head.unique head' rfl rfl
      have hab : A = B := by
        ext j
        have eq := congrFun hb j
        constructor
        · intro ha
          by_contra hn
          exact (changed j ha).2 (by simpa [blank,ha,hn] using eq.symm)
        · intro hbj
          by_contra hn
          exact (changed' j hbj).2 (by simpa [blank,hbj,hn] using eq)
      subst B
      have hz : override z A x = override z A y := by
        funext j
        by_cases ha : j ∈ A
        · simp [override,ha,reply_eq answers j ha]
        · simp [override,ha]
      have ht' := ih tail' hz rfl
      funext j
      by_cases ha : j ∈ A
      · rw [(changed j ha).1,(changed' j ha).1]
      · simpa [override,ha] using congrFun ht' j


/-- Prepending a segment changes the final image on A. The extension
lemma preserves the head scan after the tail has encoded its own stars. -/
theorem prepend {e : Res α} {t : Code w}
    (i : I) (A : Finset α) (x : Bits α)
    (pos : 0 < t.length) (fit : Fintype.card I ≤ 2^t.length)
    (len : A.card = t.length) (change : ∀ j ∈ A, r j = none ∧ e j ≠ none)
    (out : ∀ j ∉ A, e j = r j) (head : Enc (R i) hw r e t)
    (tail : Trace R hw (override r A x) z u) :
    ∃ f, Trace R hw r f (pack i t (replies A x) ++ u) := by
  obtain ⟨B,_,hB,hO⟩ := tail.stars
  have away (j) (hj : j ∈ B) : j ∉ A := by
    intro ha
    have hh := (hB j hj).1
    simp [override,ha] at hh
  let y (j : α) := (z j).getD false
  let f := override e B y
  have ext : Enc (R i) hw (override r B y) f t := by
    apply head.extend
    intro j hj
    rw [out j (away j hj)]
    simpa [override,away j hj] using (hB j hj).1
  have eq : blank f A = override r B y := by
    funext j
    by_cases ha : j ∈ A
    · have nb : j ∉ B := fun hb => away j hb ha
      simp [blank,ha,override,nb,(change j ha).1]
    · simp [blank,ha,f,override,out j ha]
  have ez : override f A x = z := by
    funext j
    by_cases hb : j ∈ B
    · have nh := (hB j hb).2
      simp [override,away j hb,f,hb,y]
      cases he : z j with
      | none => exact (nh he).elim
      | some => rfl
    · rw [show override f A x j = override r A x j from ?_,hO j hb]
      by_cases ha : j ∈ A
      · simp [override,ha]
      · simp [override,ha,f,hb,out j ha]
  refine ⟨f,Trace.cons i A x pos fit len ?_ (eq.symm ▸ ext) ?_⟩
  · intro j ha
    have nb : j ∉ B := fun hb => away j hb ha
    simpa only [f,override,if_neg nb] using change j ha
  · rwa [ez]

#print axioms Trace.unique
#print axioms prepend
end
end CircuitTransfer.Multi
