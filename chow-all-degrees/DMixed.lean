import DMixedRow
import DMean

/-! Recover independent mixed rows by combining an affine basis in
each good continuation set with the old row isolators. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace MixedProof

variable {ι : Type}

private lemma rows_image [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J]
    (F : Finset (Finset ι)) (e : J → Cube ι)
    (h : ∀ i, ∃ a, form F a (e i) ≠ 0 ∧ ∀ j, j ≠ i → form F a (e j) = 0) :
    freeRows F (univ.image e) ∧ (univ.image e).card = Fintype.card J := by
  have he : Function.Injective e := by
    intro i j hij
    obtain ⟨a, ha, hz⟩ := h j
    by_contra hn
    exact ha (hij ▸ hz i hn)
  refine ⟨?_, by rw [card_image_of_injective _ he, card_univ]⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, hz⟩ := h i
  refine ⟨a, ha, ?_⟩
  intro y hy hn
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  exact hz j (fun h => hn (congrArg e h))

private lemma loss {m U : ℕ} (hm : m ≤ U) (hu : 1000 ≤ U) :
    (m+1)^2 + (m+1)*(6*U+1) ≤ U^4 := by
  have h : m+1 ≤ 2*U := by omega
  calc
    _ ≤ (2*U)^2 + (2*U)*(7*U) :=
      Nat.add_le_add (Nat.pow_le_pow_left h _) (Nat.mul_le_mul h (by omega))
    _ = 18 * U^2 := by ring
    _ ≤ U^2 * U^2 := Nat.mul_le_mul_right _ ((show 18 ≤ 1000^2 by decide).trans
      (Nat.pow_le_pow_left hu _))
    _ = _ := by ring

variable [DecidableEq ι] {H K : Finset ι} {S : Finset (Cube ι)}

private lemma total (T : ↥S → Finset (Cube ↥(K \ H))) {U : ℕ}
    (hs : (monos H 1).card ≤ S.card + 0) (hm : H.card ≤ U) (hu : 1000 ≤ U)
    (ht : ∀ x, (K \ H).card ≤ (T x).card + (6*U+1)) :
    (mixed H K).card ≤ Fintype.card (Σ x : ↥S, ↥(T x)) + U^4 := by
  let r := (K \ H).card - (6*U+1)
  have hcount : (monos H 1).card * r ≤ Fintype.card (Σ x : ↥S, ↥(T x)) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ S.card * r := Nat.mul_le_mul_right _ hs
      _ = ∑ _x : ↥S, r := by simp
      _ ≤ _ := sum_le_sum fun x _ => by
        rw [Fintype.card_coe]
        exact Nat.sub_le_iff_le_add.mpr (ht x)
  have hc := Nat.mul_le_mul_left (monos H 1).card
    (show (K \ H).card ≤ r + (6*U+1) by unfold r; omega)
  rw [Nat.mul_add] at hc
  have hmixed := count_mixed H K
  rw [monos_one] at hcount hc hmixed
  have hcost := loss hm hu
  omega

private lemma combine [Fintype ι] (hHK : H ⊆ K) (hs : freeRows (monos H 1) S)
    (T : ↥S → Finset (Cube ↥(K \ H))) (ht : ∀ x, Q.SelectProof.separates (T x))
    (y : ∀ x, ↥(T x) → Cube ι) (hy : ∀ x z, project (K \ H) (y x z) = z.val) :
    let J := Σ x : ↥S, ↥(T x)
    let e := fun i : J => mix H i.1.val (y i.1 i.2)
    freeRows (mixed H K) (univ.image e) ∧ (univ.image e).card = Fintype.card J := by
  dsimp only
  apply rows_image
  rintro ⟨x, z⟩
  obtain ⟨a, ha, ha'⟩ := hs x.val x.property
  obtain ⟨b, hb, hb'⟩ := ht x z.val z.property
  obtain ⟨c, hc⟩ := form_product hHK a b
  refine ⟨c, ?_, ?_⟩
  · rw [hc, form_old, project_new, hy]
    exact mul_ne_zero ha hb
  · rintro ⟨x', z'⟩ hn
    rw [hc, form_old, project_new, hy]
    by_cases h : x' = x
    · subst x'
      have hne : z'.val ≠ z.val := by
        intro hz
        have he : z' = z := Subtype.ext hz
        exact hn (by rw [he])
      rw [hb' _ z'.property hne, mul_zero]
    · rw [ha' _ x'.property (fun e => h (Subtype.ext e)), zero_mul]

end MixedProof

open MixedProof in
theorem mixed_start : MixedStart := by
  intro ι inst dec H K w U B hw hHK hm hu hB hr
  obtain ⟨S, hs, hc, hg⟩ := hr
  have hf (x : ↥S) : ∃ T : Finset (Cube ↥(K \ H)), Q.SelectProof.separates T ∧
      (K \ H).card ≤ T.card + (6*U+1) ∧
      ∀ z ∈ T, ∃ y, project (K \ H) y = z ∧ err B ≤ cond K w (mix H x.val y) := by
    refine fiber (K \ H) (fun y => cond K w (mix H x.val y)) (6*U) B hB
      (fun _ => (cond_wt K hw _).2) ?_
    change err (6*U) ≤ cond H (cond K w) x.val
    rw [cond_iter hHK]
    exact hg _ x.property
  choose T ht using hf
  have hy (x : ↥S) (z : ↥(T x)) : ∃ y, project (K \ H) y = z.val ∧
      err B ≤ cond K w (mix H x.val y) := (ht x).2.2 z.val z.property
  choose y hy using hy
  let J := Σ x : ↥S, ↥(T x)
  let e := fun i : J => mix H i.1.val (y i.1 i.2)
  obtain ⟨hfree, hcount⟩ := combine hHK hs T (fun x => (ht x).1) y (fun x z => (hy x z).1)
  refine ⟨univ.image e, hfree, ?_, ?_⟩
  · exact (total T hc hm hu (fun x => (ht x).2.1)).trans
      (Nat.add_le_add_right hcount.ge _)
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact (hy i.1 i.2).2

#print axioms mixed_start

end
end Chow.Deg
