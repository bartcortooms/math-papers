import DRowsTarget

/-! Counting the head monomials used in the interpolating rows. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type}

theorem mem_monos {H S : Finset ι} {d : ℕ} :
    S ∈ monos H d ↔ S ⊆ H ∧ S.card ≤ d := by
  rw [monos, mem_filter, mem_powerset]

variable [DecidableEq ι]

theorem monos_one (H : Finset ι) : (monos H 1).card = H.card + 1 := by
  let f : ι → Finset ι := fun i => {i}
  have he : monos H 1 = insert ∅ (H.image f) := by
    ext S
    rw [mem_monos, mem_insert, mem_image]
    constructor
    · rintro ⟨hS, hs⟩
      rcases Nat.eq_zero_or_pos S.card with h0 | hp
      · exact Or.inl (card_eq_zero.mp h0)
      · obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
        exact Or.inr ⟨i, singleton_subset_iff.mp hS, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp
      · simp [f, hi]
  have h0 : ∅ ∉ H.image f := by simp [f]
  have hf : Function.Injective f := Finset.singleton_injective
  rw [he, card_insert_of_notMem h0, card_image_of_injective H hf]

theorem monos_bound (H : Finset ι) (d : ℕ) :
    (monos H d).card ≤ (H.card+1)^d := by
  induction d with
  | zero =>
    have he : monos H 0 = {∅} := by
      ext S
      rw [mem_monos]
      simp only [Nat.le_zero, card_eq_zero, mem_singleton]
      exact ⟨And.right, fun h => ⟨h.symm ▸ empty_subset H, h⟩⟩
    simp [he]
  | succ d ih =>
    let P := monos H 1 ×ˢ monos H d
    let join (p : Finset ι × Finset ι) := p.1 ∪ p.2
    have hc : monos H (d+1) ⊆ P.image join := by
      intro S h
      obtain ⟨hS, hs⟩ := mem_monos.mp h
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact mem_image.mpr ⟨(∅,∅), by simp [P, mem_monos], by simp [join]⟩
      · refine mem_image.mpr ⟨({i}, S.erase i), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_monos.mpr ⟨singleton_subset_iff.mpr (hS hi), le_rfl⟩
        · refine mem_monos.mpr ⟨(erase_subset i S).trans hS, ?_⟩
          rw [card_erase_of_mem hi]
          omega
        · exact (singleton_union i (S.erase i)).trans (insert_erase hi)
    calc
      _ ≤ P.card := (card_le_card hc).trans card_image_le
      _ = (H.card+1) * (monos H d).card := by rw [show P = _ ×ˢ _ from rfl, card_product, monos_one]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

#print axioms Chow.Deg.monos_bound
#print axioms Chow.Deg.monos_one
#print axioms Chow.Deg.mem_monos
end
end Chow.Deg
