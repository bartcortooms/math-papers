import QStageTarget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

/-! Affine row interpolation and a projection bound for cube points in a hull. -/
namespace Chow.Q.SelectProof
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def separates (S : Finset (Cube ι)) : Prop :=
  ∀ x ∈ S, ∃ a : Option ι → ℝ, aff a x ≠ 0 ∧ ∀ z ∈ S, z ≠ x → aff a z = 0

theorem count_rows {S : Finset (Cube ι)} (hS : separates S) :
    S.card ≤ Fintype.card ι + 1 := by
  have hi : LinearIndependent ℝ (fun x : S => coord x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf x
    obtain ⟨a, ha, hz⟩ := hS x x.property
    have ht : ∑ z : S, f z * aff a z.val = 0 := by
      simp only [aff, mul_sum, mul_left_comm (f _) (a _)]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      have h := congrFun hf j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← mul_sum, h, mul_zero]
    rw [sum_eq_single x] at ht
    · exact (mul_eq_zero.mp ht).resolve_right ha
    · intro z _ hne
      rw [hz z z.property (fun e => hne (Subtype.ext e)), mul_zero]
    · simp
  simpa only [Fintype.card_coe, Module.finrank_pi, Fintype.card_option]
    using hi.fintype_card_le_finrank

theorem outside {S : Finset (Cube ι)} {x : Cube ι} (h : ¬hull S x) : x ∉ S :=
  fun hx => h (fun _ ha => ha _ hx)

theorem extend {S : Finset (Cube ι)} {x : Cube ι}
    (hS : separates S) (hx : ¬hull S x) : separates (insert x S) := by
  unfold hull at hx
  push_neg at hx
  obtain ⟨b, hb, hbx⟩ := hx
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · refine ⟨b, hbx, fun z hz hn => hb z ((mem_insert.mp hz).resolve_left hn)⟩
  obtain ⟨a, hay, ha⟩ := hS y hy
  let c := fun j => aff b x * a j - aff a x * b j
  have he (z : Cube ι) : aff c z = aff b x * aff a z - aff a x * aff b z := by
    simp only [aff, c, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  refine ⟨c, ?_, ?_⟩
  · rw [he, hb y hy, mul_zero, sub_zero]
    exact mul_ne_zero hbx hay
  · intro z hz hne
    rw [he]
    rcases mem_insert.mp hz with rfl | hz
    · ring
    · rw [ha z hz hne, hb z hz, mul_zero, mul_zero, sub_zero]

theorem initial_basis (A : Finset (Cube ι)) :
    ∃ B : Finset (Cube ι), B ⊆ A ∧ separates B ∧ ∀ x ∈ A, hull B x := by
  let C := A.powerset.filter separates
  have hC : C.Nonempty := ⟨∅, by simp [C, separates]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image C card hC
  obtain ⟨hb,hsep⟩ := mem_filter.mp hB
  have hsub := mem_powerset.mp hb
  refine ⟨B, hsub, hsep, fun x hx => ?_⟩
  by_contra hn
  have he : insert x B ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub), extend hsep hn⟩
  have h := hmax _ he
  rw [card_insert_of_notMem (outside hn)] at h
  omega

variable [DecidableEq ι]

private def unitCol (i : ι) (j : Option ι) : ℝ := if j = some i then 1 else 0

private theorem unit_eval (i : ι) (x : Cube ι) :
    aff (unitCol i) x = bit (x i) := by
  simp [aff, unitCol, coord]

private theorem determined {κ : Type} [Fintype κ] (B : Finset (Cube ι)) (a : κ → ι)
    (hsp : Submodule.span ℝ (Set.range (fun j => fun z : B => bit (z.val (a j)))) =
      Submodule.span ℝ (Set.range (fun i => fun z : B => bit (z.val i))))
    (x y : Cube ι) (hx : hull B x) (hy : hull B y)
    (hxy : ∀ j, x (a j) = y (a j)) : x = y := by
  funext i
  have hmem : (fun z : B => bit (z.val i)) ∈
      Submodule.span ℝ (Set.range (fun j => fun z : B => bit (z.val (a j)))) := by
    rw [hsp]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let w : Option ι → ℝ := (∑ j, c j • unitCol (a j)) - unitCol i
  have hw (z : Cube ι) : aff w z = (∑ j, c j * bit (z (a j))) - bit (z i) := by
    have hs : aff (∑ j, c j • unitCol (a j)) z = ∑ j, c j * aff (unitCol (a j)) z := by
      simp only [aff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum,
        mul_assoc]
      exact sum_comm
    have ht : aff w z = aff (∑ j, c j • unitCol (a j)) z - aff (unitCol i) z := by
      simp only [aff, w, Pi.sub_apply, sub_mul, sum_sub_distrib]
    simp only [ht, hs, unit_eval]
  have hz (z : Cube ι) (h : z ∈ B) : aff w z = 0 := by
    rw [hw, sub_eq_zero]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨z,h⟩
  have h₁ := hx w hz
  have h₂ := hy w hz
  rw [hw, sub_eq_zero] at h₁ h₂
  have he : bit (x i) = bit (y i) := by
    rw [← h₁, ← h₂]
    simp only [hxy]
  cases hxi : x i <;> cases hyi : y i <;> first | rfl | norm_num [hxi, hyi, bit, zi] at he

/-- Choose independent columns of the restricted coordinate matrix. Their
values determine each cube point in the hull, even off the original rows. -/
theorem hull_bound (A B : Finset (Cube ι)) (hh : ∀ x ∈ A, hull B x) :
    A.card ≤ 2^B.card := by
  let v (i : ι) (z : B) := bit (z.val i)
  obtain ⟨κ, a, ha, hsp, hi⟩ := exists_linearIndependent' ℝ v
  letI : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card κ ≤ B.card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank
  let f : A → Cube κ := fun x j => x.val (a j)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (determined B a hsp x y (hh _ x.property) (hh _ y.property)
      (fun j => congrFun he j))
  have hc' := Fintype.card_le_of_injective f hf
  simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc'
  exact hc'.trans (Nat.pow_le_pow_right (by decide) hc)

end
end Chow.Q.SelectProof
