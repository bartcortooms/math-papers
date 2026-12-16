import DLeadingExpansion

/-! Recover the top degree outside a larger head by interpolating the
head factors of those original top monomials that survive promotion. -/
namespace Chow.Deg
noncomputable section
open Finset
namespace LeadingProof

theorem top_iff {ι : Type} [DecidableEq ι] {M H K : Finset ι} {t : ℕ}
    (hHK : H ⊆ K) (h : (M \ H).card ≤ t) :
    (M \ K).card = t ↔ (M \ H).card = t ∧ Disjoint (M \ H) K := by
  have hsub : M \ K ⊆ M \ H := by
    intro i hi
    obtain ⟨hm, hk⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hm, fun hh => hk (hHK hh)⟩
  constructor
  · intro ht
    have he : M \ K = M \ H := eq_of_subset_of_card_le hsub (h.trans ht.ge)
    rw [← he]
    exact ⟨ht, disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2⟩
  · rintro ⟨ht, hd⟩
    have he : M \ K = M \ H := by
      refine Subset.antisymm hsub fun i hi => ?_
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, disjoint_left.mp hd hi⟩
    rw [he, ht]

end LeadingProof
open LeadingProof

theorem leading : Leading := by
  intro ι _ _ d t D H K F q w P Y _ hHK hq ht hg x hx
  rw [highest, expansion]
  simp only [purePart_fiber hq, mul_sum]
  rw [sum_comm (s := (univ : Finset ↥Y.S))]
  refine sum_congr rfl fun M _ => ?_
  by_cases hz : mom q M = 0
  · simp [hz]
  have hle : (M \ H).card ≤ t := le_of_not_gt fun h => hz (ht M h)
  have he := top_iff hHK hle
  by_cases h : (M \ H).card = t ∧ Disjoint (M \ H) K
  · simp only [if_pos h, if_pos (he.mpr h)]
    rw [chi_split M H x, Y.interp x hx (M ∩ H) (hg.top M h.1 hz)]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · simp [h, mt he.mp h]

#print axioms Chow.Deg.leading

end
end Chow.Deg
