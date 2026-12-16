import QDigits

namespace Chow.Q
noncomputable section
open Finset Joint
open scoped Classical

theorem features : Isolate → Slope → Budget → Features := by
  intro hi ha hb ι κ _ _ _ _ L s u a q S D t hL hm hq hs ht hsmall
  obtain ⟨E, h⟩ := entries hi ha u hL hq hs ht hsmall
  have hc : Fintype.card ↥S ≤ Fintype.card ι + 1 := by
    simpa using hs.count
  have hd (i : ↥S) : L ≤ D i := hs.lo _ i.property
  have hsum : (∑ i : ↥S, D i) ≤ 4 * level L s := by
    rw [univ_eq_attach, sum_attach]
    exact hs.total
  obtain ⟨hn, hw, hr, hq', hcard, hB⟩ := hb ↥S L (Fintype.card ι) s (fun i => D i)
    (fun i => (E i).n) hL hs.range_s hm hc hd hsum (fun i => (h i).number)
  refine ⟨Digits E, inferInstance, inferInstance, coeff E u t, box E, digit E, residual E q t,
    box_ge E, digit_bound E, ?_, (box_bound E h).trans hw, digit_poly E, paired_residual E hq.1 t,
    ?_, Joint.identity E h u q⟩
  · simpa only [Digits, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
      Fintype.card_sigma, Fintype.card_fin] using hn
  · have hc' : (Fintype.card ↥S:ℝ) ≤ (Fintype.card ι:ℝ) + 1 := by exact_mod_cast hc
    exact residual_bound E (fun i => le_trans (by omega : 1 ≤ L) (hd i)) h ht q hB
      (hc'.trans hcard) hr (hq.2.trans hq')

#print axioms features
end
end Chow.Q
