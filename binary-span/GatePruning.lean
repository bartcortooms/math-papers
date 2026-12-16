import CoreTransfer
import Mathlib.Data.Prod.Lex
/-!
Convert the pruning statement for ordered offers to a one-sided error bound.
The full compressed function, not a pruned sublist, goes to the next gate.
-/
namespace SharpSpan.Separation
open Finset
noncomputable section
open scoped Classical

variable {α V : Type} [DecidableEq α] [Fintype V] {t b : ℕ}

def Captures (Y : V → Finset α) (q : V → ℝ) (t M : ℕ) (ε : ℝ) :=
  ∀ g, Short t g →
    ∃ K : Finset (Finset α), K.card ≤ M ∧
      mass q (univ.filter fun v => ¬ ∃ C ∈ K, C ⊆ Y v ∧ g C = g (Y v)) ≤ ε

theorem increase {Y : V → Finset α} {q : V → ℝ} {M : ℕ} {ε δ : ℝ}
    (hq : ∀ v, 0 ≤ q v) (d0 : 0 ≤ δ)
    (capture : Captures Y q t M ε) {f g : Finset α → ℝ}
    (hg : Short t g) (safe : ∀ C, Safe q Y δ f C (g C)) :
    mass q (univ.filter fun v => f (Y v) < g (Y v)) ≤ ε + M * δ := by
  obtain ⟨K,hK,small⟩ := capture g hg
  let A (C : Finset α) := univ.filter fun v => C ⊆ Y v ∧ f (Y v) < g C
  have bound : mass q (K.biUnion A) ≤ (M:ℝ) * δ := by
    refine (mass_cover hq K A).trans ?_
    apply le_trans (sum_le_sum (s := K) fun i _ => safe i)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) d0
  apply le_trans _ (add_le_add small bound)
  apply le_trans _ (mass_union hq _ _)
  apply mass_mono hq
  intro v hv
  obtain ⟨hu,lt⟩ := mem_filter.mp hv
  by_cases he : ∃ C ∈ K, C ⊆ Y v ∧ g C = g (Y v)
  · obtain ⟨C,hC,sub,val⟩ := he
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨C,hC,mem_filter.mpr ⟨hu,sub,by rw [val]; exact lt⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hu,he⟩)

def uniformWeight (V : Type) [Fintype V] (_ : V) : ℝ := 1 / Fintype.card V

theorem weightPos (v : V) : 0 ≤ uniformWeight V v := by
  unfold uniformWeight
  positivity

theorem weightTotal [Nonempty V] : mass (uniformWeight V) univ = 1 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mass, uniformWeight, hp]

private theorem omitMass {I : Type} [Fintype I] [LinearOrder I] (w : V → I)
    (K : Finset I) :
    mass (uniformWeight V) (univ.filter fun v => w v ∉ K) =
      ∑ i ∈ Kᶜ, winMass w i := by
  unfold mass uniformWeight winMass uniformMean wins
  simp only [div_eq_mul_inv, sum_mul]
  rw [sum_filter, sum_comm]
  apply sum_congr rfl
  intro v _
  simp [ite_mul, mem_compl]

variable [Fintype α]

def marked (B : α → V → Bool) (v : V) := univ.filter fun i => B i v = true

omit [DecidableEq α] [Fintype V] in
@[simp] theorem mem_marked {B : α → V → Bool} {v : V} {i : α} :
    i ∈ marked B v ↔ B i v = true := by simp [marked]

omit [Fintype α] in
private theorem selectOffers {I : Type} [Fintype I] [LinearOrder I]
    (w : V → I) (K : Finset I) (T : I → Finset α)
    (Y : V → Finset α) (g : Finset α → ℝ)
    (ok : ∀ v, T (w v) ⊆ Y v) (value : ∀ v, g (T (w v)) = g (Y v)) :
    mass (uniformWeight V) (univ.filter fun v => ¬ ∃ C ∈ K.image T, C ⊆ Y v ∧ g C = g (Y v)) ≤
      ∑ i ∈ Kᶜ, winMass w i := by
  rw [← omitMass]
  apply mass_mono weightPos
  intro v hv
  refine mem_filter.mpr ⟨mem_univ v,?_⟩
  intro hk
  apply (mem_filter.mp hv).2
  exact ⟨T (w v),mem_image.mpr ⟨w v,hk,rfl⟩,ok v,value v⟩

/-- Pull a family of bounded degree bit tests through the priority ordering
induced by the scores, breaking ties by an arbitrary fixed enumeration. -/
theorem capture_bits [AddCommGroup V] [Module (ZMod 2) V]
    {a : ℕ} (B : α → V → Bool) (P : α → V → ZMod 2)
    (matchBit : ∀ i v, B i v = true ↔ P i v = 1)
    (degree : ∀ (d : Maps V (16*(a*t+b+1))) i,
      LowDegree (fun x => P i (affineEval d x)) a) :
    Captures (marked B) (uniformWeight V) t (2^(16*(a*t+b+1))) (1/2^b) := by
  intro g hg
  let I := {T : Finset α // T.card ≤ t}
  let idx := Fintype.equivFin I
  let key := fun i : I => toLex (-g i.val, idx i)
  have inj : Function.Injective key := fun i j he =>
    idx.injective (congrArg (fun z => (ofLex z).2) he)
  letI : LinearOrder I := LinearOrder.lift' key inj
  let A v := univ.filter (fun i : I => i.val ⊆ marked B v)
  have valid (v : V) : (A v).Nonempty := by
    obtain ⟨T,sub,ht,_⟩ := hg.2 (marked B v)
    exact ⟨⟨T,ht⟩,mem_filter.mpr ⟨mem_univ _,sub⟩⟩
  let w (v : V) := (A v).min' (valid v)
  have ok (v : V) : (w v).val ⊆ marked B v :=
    (mem_filter.mp (min'_mem _ (valid v))).2
  have value (v : V) : g (w v).val = g (marked B v) := by
    refine le_antisymm (hg.1 (ok v)) ?_
    obtain ⟨T,sub,ht,e⟩ := hg.2 (marked B v)
    let i : I := ⟨T,ht⟩
    have le : key (w v) ≤ key i :=
      min'_le (A v) i (mem_filter.mpr ⟨mem_univ _,sub⟩)
    have hne : -g (w v).val ≤ -g T := (Prod.Lex.toLex_le_toLex'.mp le).1
    rw [← e]
    exact neg_le_neg_iff.mp hne
  let offer (i : I) (v : V) := ∏ j ∈ i.val, P j v
  have avail (v : V) : offer (w v) v = 1 :=
    prod_eq_one fun j hj => (matchBit j v).mp (mem_marked.mp (ok v hj))
  have earlier (i : I) (v : V) (lt : key i < key (w v)) : offer i v = 0 := by
    have no : ¬ i.val ⊆ marked B v := fun sub =>
      (not_lt_of_ge (show key (w v) ≤ key i from
        min'_le (A v) i (mem_filter.mpr ⟨mem_univ _,sub⟩))) lt
    obtain ⟨j,hj,hno⟩ := not_subset.mp no
    have bit : P j v ≠ 1 := fun e => hno (mem_marked.mpr ((matchBit j v).mpr e))
    exact prod_eq_zero hj ((show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ bit)
  have hd (d : Maps V (16*(a*t+b+1))) (i : I) :
      LowDegree (fun x => offer i (affineEval d x)) (a*t) :=
    (LowDegree.prod i.val (fun j x => P j (affineEval d x))
      (fun j _ => degree d j)).mono (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ i.property)
  obtain ⟨K,hK,hm⟩ := prune_low_degree b w offer avail earlier hd
  refine ⟨K.image Subtype.val,card_image_le.trans hK,?_⟩
  exact (selectOffers w K Subtype.val (marked B) g ok value).trans hm

theorem capture_affine [AddCommGroup V] [Module (ZMod 2) V]
    (B : α → V → Bool) (a : α → V →ₗ[ZMod 2] ZMod 2) (c : α → ZMod 2)
    (affine : ∀ i v, B i v = decide (a i v + c i = 1)) (t b : ℕ) :
    Captures (marked B) (uniformWeight V) t (2^(16*(t+b+1))) (1/2^b) := by
  simpa only [one_mul] using capture_bits (t := t) (b := b) (a := 1) B
    (fun i v => a i v + c i) (fun i v => by simp [affine])
    (fun d i => affine_bit (a i) (c i) d)

end
end SharpSpan.Separation
