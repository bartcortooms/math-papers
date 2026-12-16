import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic

/-!
Squarefree monomials on the binary cube and the deterministic rank step
of the winner pruning argument. Only the availability predicates need
bounded degree. The winner predicates themselves need no degree bound.
-/
namespace SharpSpan
open Finset
noncomputable section

variable {h s t : ℕ}

private def cubeMon (a : Finset (Fin h)) (x : Fin h → ZMod 2) : ZMod 2 :=
  ∏ i ∈ a, x i

private def smallSets (h t : ℕ) :=
  (univ : Finset (Fin h)).powerset.filter (fun a => a.card ≤ t)

private def generators (h t : ℕ) (a : ↥(smallSets h t)) := cubeMon a.val

/-- Membership in the span of squarefree monomials of degree at most t. -/
def LowDegree (f : (Fin h → ZMod 2) → ZMod 2) (t : ℕ) : Prop :=
  f ∈ Submodule.span (ZMod 2) (Set.range (generators h t))

private theorem mon_low (a : Finset (Fin h)) (ha : a.card ≤ t) :
    LowDegree (cubeMon a) t := by
  apply Submodule.subset_span
  exact ⟨⟨a, by simp [smallSets, ha]⟩, rfl⟩

namespace LowDegree
variable {f g : (Fin h → ZMod 2) → ZMod 2}

theorem mono (hf : LowDegree f s) (hst : s ≤ t) : LowDegree f t := by
  unfold LowDegree at *
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  have hc : a.card ≤ s := (mem_filter.mp ha).2
  exact ⟨⟨a, by simp [smallSets, hc.trans hst]⟩, rfl⟩

theorem add (hf : LowDegree f t) (hg : LowDegree g t) :
    LowDegree (f + g) t :=
  Submodule.add_mem _ hf hg

theorem smul (hf : LowDegree f t) (c : ZMod 2) :
    LowDegree (c • f) t :=
  Submodule.smul_mem _ c hf

theorem const (c : ZMod 2) (t : ℕ) :
    LowDegree (fun _ : Fin h → ZMod 2 => c) t := by
  have h1 := (mon_low (t := t) (∅ : Finset (Fin h)) (by simp)).smul c
  have he : c • cubeMon (∅ : Finset (Fin h)) = fun _ => c := by
    funext x
    simp [cubeMon]
  rwa [he] at h1

theorem var (i : Fin h) : LowDegree (fun x => x i) 1 := by
  have h1 := mon_low (t := 1) ({i} : Finset (Fin h)) (by simp)
  have he : cubeMon {i} = fun x => x i := by funext x; simp [cubeMon]
  rwa [he] at h1

private theorem mon_mul (a b : Finset (Fin h)) :
    cubeMon a * cubeMon b = cubeMon (a ∪ b) := by
  funext x
  change (∏ i ∈ a, x i) * (∏ i ∈ b, x i) = ∏ i ∈ a ∪ b, x i
  have hab : a ∩ b ⊆ a ∪ b := inter_subset_left.trans subset_union_left
  have hid : ∀ z : ZMod 2, z*z = z := by decide
  rw [← prod_union_inter, ← prod_sdiff hab, mul_assoc, hid]

theorem mul (hf : LowDegree f s) (hg : LowDegree g t) :
    LowDegree (f * g) (s+t) := by
  unfold LowDegree at hf hg
  refine Submodule.span_induction₂
    (p := fun x y _ _ => LowDegree (x * y) (s+t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨⟨a, ha⟩, rfl⟩ ⟨⟨b, hb⟩, rfl⟩
    change LowDegree (cubeMon a * cubeMon b) (s+t)
    rw [mon_mul]
    exact mon_low _ ((card_union_le a b).trans
      (Nat.add_le_add (mem_filter.mp ha).2 (mem_filter.mp hb).2))
  · intro y _
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ a b
    rw [add_mul]
    exact a.add b
  · intro x y z _ _ _ a b
    rw [mul_add]
    exact a.add b
  · intro r x y _ _ a
    rw [smul_mul_assoc]
    exact a.smul r
  · intro r x y _ _ a
    rw [mul_smul_comm]
    exact a.smul r

theorem sum {I : Type*} (A : Finset I) (v : I → (Fin h → ZMod 2) → ZMod 2)
    (hv : ∀ i ∈ A, LowDegree (v i) t) :
    LowDegree (fun x => ∑ i ∈ A, v i x) t := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (const (h := h) 0 t)
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih fun j hj => hv j (mem_insert_of_mem hj))

theorem prod {I : Type*} (A : Finset I) (v : I → (Fin h → ZMod 2) → ZMod 2)
    (hv : ∀ i ∈ A, LowDegree (v i) t) :
    LowDegree (fun x => ∏ i ∈ A, v i x) (A.card * t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (const (h := h) 1 0)
  | @insert i A hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (A.card * t)]
    exact (hv i (mem_insert_self _ _)).mul (ih fun j hj => hv j (mem_insert_of_mem hj))

end LowDegree

/-- Each different winner on a fixed affine test contributes one independent row. -/
theorem triangular_count {h t : ℕ} {S : Type} [Fintype S] [LinearOrder S]
    (f : S → (Fin h → ZMod 2) → ZMod 2) (u : S → Fin h → ZMod 2)
    (diagonal : ∀ i, f i (u i) = 1) (tri : ∀ i j, i < j → f i (u j) = 0)
    (deg : ∀ i, LowDegree (f i) t) :
    Fintype.card S ≤ ((Finset.univ : Finset (Fin h)).powerset.filter
      (fun a => a.card ≤ t)).card := by
  classical
  have lin : LinearIndependent (ZMod 2) f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    by_contra hi
    let A := univ.filter (fun j => g j ≠ 0)
    have hne : A.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let j := A.max' hne
    have hj : g j ≠ 0 := (mem_filter.mp (A.max'_mem hne)).2
    have hzero := congrFun hg (u j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzero
    rw [sum_eq_single_of_mem j (mem_univ _), diagonal, mul_one] at hzero
    · exact hj hzero
    · intro k _ hkj
      by_cases hk : g k = 0
      · rw [hk, zero_mul]
      have hle : k ≤ j := A.le_max' k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      rw [tri k j (lt_of_le_of_ne hle hkj), mul_zero]
  let V := Submodule.span (ZMod 2) (Set.range (generators h t))
  haveI : Module.Finite (ZMod 2) V :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have sub : Submodule.span (ZMod 2) (Set.range f) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact deg i
  calc
    Fintype.card S = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) :=
      (finrank_span_eq_card lin).symm
    _ ≤ Module.finrank (ZMod 2) V := Submodule.finrank_mono sub
    _ ≤ Fintype.card ↥(smallSets h t) := finrank_range_le_card (R := ZMod 2) (generators h t)
    _ = (smallSets h t).card := Fintype.card_coe _

#print axioms triangular_count

end
end SharpSpan
