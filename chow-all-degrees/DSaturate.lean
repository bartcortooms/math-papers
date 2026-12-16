import DSaturateGreedy

/-!
For a fixed cut, directed cells correspond injectively to hyperedges.
Every edge of size t+1 is captured by at least a 2^(-(t+1)) fraction of
cuts, by prescribing which one of its vertices is on the first side.
-/
namespace Chow.Deg
noncomputable section
open Finset
namespace Saturation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

private def cells (t : ℕ) (H : Finset ι) : Finset (ι × Finset ι) :=
  univ.filter fun z => z.1 ∈ H ∧ z.2.card = t ∧ Disjoint z.2 H

private def edge (z : ι × Finset ι) := insert z.1 z.2

private def captured (t : ℕ) (H : Finset ι) := (cells t H).image edge

private lemma cell_inj (t : ℕ) (H : Finset ι) :
    Set.InjOn edge (↑(cells t H) : Set (ι × Finset ι)) := by
  rintro ⟨i,S⟩ h ⟨j,T⟩ h' he
  obtain ⟨hi,_,hs⟩ := (mem_filter.mp h).2
  obtain ⟨_,_,ht⟩ := (mem_filter.mp h').2
  change insert i S = insert j T at he
  have hn : i ∉ T := fun hit => disjoint_left.mp ht hit hi
  have hij := (mem_insert.mp (show i ∈ insert j T from he ▸ mem_insert_self _ _)).resolve_right hn
  subst j
  have hs' : i ∉ S := fun his => disjoint_left.mp hs his hi
  have hst := congrArg (fun U : Finset ι => U.erase i) he
  simp only [erase_insert hn, erase_insert hs'] at hst
  rw [hst]

private lemma cut_sum (t : ℕ) (H : Finset ι) (w : Finset ι → ℝ) :
    (∑ i, ∑ S, cut t H w i S) = ∑ E ∈ captured t H, w E := by
  rw [captured, sum_image (cell_inj t H), cells, sum_filter, Fintype.sum_prod_type]
  rfl

private lemma cut_load (t : ℕ) (H : Finset ι) (w : Finset ι → ℝ)
    (hw : ∀ E, 0 ≤ w E) (i : ι) :
    (∑ j, ∑ S, cut t H (fun E => if i ∈ E then w E else 0) j S) ≤ load w i := by
  rw [cut_sum, load]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro E _ _
  split
  · exact hw E
  · exact le_rfl

private lemma valid_cut {a w : Finset ι → ℝ} (hw : Packing t a w) (H : Finset ι) :
    cap t (cut t H a) (cut t H w) := by
  have hn (E) := (hw.range E).1
  constructor
  · intro i S
    unfold cut
    split
    · exact hw.range _
    · simp
  refine ⟨?_, ?_, ?_⟩
  · intro i S hs
    simp [cut, hs]
  · intro i
    let u (E : Finset ι) := if i ∈ E then w E else 0
    have hu (j : ι) : 0 ≤ ∑ S, cut t H u j S := by
      apply sum_nonneg
      intro S _
      unfold cut u
      split_ifs <;> first | exact hn _ | exact le_rfl
    have he (S : Finset ι) : cut t H w i S = cut t H u i S := by simp [cut, u]
    simp only [he]
    exact (single_le_sum (f := fun j => ∑ S, cut t H u j S) (fun j _ => hu j) (mem_univ i)).trans
      ((cut_load t H w hn i).trans (hw.capacity i))
  · intro v
    refine le_trans ?_ ((cut_load t H w hn v).trans (hw.capacity v))
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro S _
    by_cases h : v ∈ S
    · simp [cut, h]
    · simp only [if_neg h, cut]
      split_ifs <;> first | exact hn _ | exact (le_refl (0:ℝ))

private lemma count_cuts (E : Finset ι) (hE : E.card = t+1) :
    Fintype.card (Finset ι) ≤
      2^(t+1) * (univ.filter fun H : Finset ι => E ∈ captured t H).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < E.card by omega)
  have miss (S : Finset ι) (hS : S ∈ Eᶜ.powerset) : i ∉ S :=
    fun his => mem_compl.mp (mem_powerset.mp hS his) hi
  calc
    _ = 2^(t+1) * Eᶜ.powerset.card := by
      rw [Fintype.card_finset, card_powerset, ← hE, ← pow_add, card_add_card_compl]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card_of_injOn (fun S => insert i S)
      · intro S hS
        apply mem_filter.mpr
        refine ⟨mem_univ _, mem_image.mpr ⟨(i,E.erase i), ?_, insert_erase hi⟩⟩
        apply mem_filter.mpr
        refine ⟨mem_univ _, mem_insert_self _ _, ?_, ?_⟩
        · simp [card_erase_of_mem hi, hE]
        · apply disjoint_insert_right.mpr
          refine ⟨notMem_erase _ _, disjoint_left.mpr ?_⟩
          intro j hj hjs
          exact mem_compl.mp (mem_powerset.mp hS hjs) (mem_of_mem_erase hj)
      · intro S hS T hT he
        change insert i S = insert i T at he
        rw [← erase_insert (miss S hS), ← erase_insert (miss T hT), he]

private lemma captured_mass {a w : Finset ι → ℝ} (hw : Packing t a w) (E : Finset ι) :
    (Fintype.card (Finset ι):ℝ) * w E ≤
      2^(t+1) * (∑ H : Finset ι, if E ∈ captured t H then w E else 0) := by
  by_cases hc : E.card = t+1
  · rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_cuts E hc) (hw.range E).1
  · simp [hw.size E hc]

private lemma mass_bound {a w : Finset ι → ℝ} (hw : Packing t a w) (M : ℝ)
    (hcut : ∀ H : Finset ι, ∀ u : ι → Finset ι → ℝ,
      cap t (cut t H a) u → (∑ i, ∑ S, u i S) ≤ M) :
    ∑ E, w E ≤ 2^(t+1) * M := by
  have he (H : Finset ι) : (∑ E, if E ∈ captured t H then w E else 0) ≤ M := by
    rw [sum_ite_mem_eq, ← cut_sum]
    exact hcut H (cut t H w) (valid_cut hw H)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Finset ι) by positivity)
  rw [mul_sum]
  apply (sum_le_sum fun E _ => captured_mass hw E).trans
  rw [← mul_sum, sum_comm, mul_left_comm (Fintype.card (Finset ι):ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const, nsmul_eq_mul, card_univ] using
    sum_le_sum (s := univ) (fun H _ => he H)

end Saturation

open Saturation in
theorem saturate : Saturate := by
  intro ι _ _ t a M _ hm hcut
  obtain ⟨w, hw, hdone⟩ := greedy t a
  let H := univ.filter fun i => 1 ≤ load w i
  have htotal := mass_bound hw M hcut
  have hM : 0 ≤ M := zero_le_one.trans hm
  refine ⟨H, ?_, ?_⟩
  · have hfactor : (t:ℝ)+1 ≤ 2^(t+1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := t+1)).le
    calc
      _ = ∑ _i ∈ H, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ H, load w i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, load w i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          sum_nonneg fun E _ => by split; exacts [(hw.range E).1, le_rfl]
      _ ≤ 2^(t+1) * (2^(t+1) * M) := by
        rw [load_total hw]
        exact mul_le_mul hfactor htotal (sum_nonneg fun E _ => (hw.range E).1) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hM
  · refine le_trans ?_ (htotal.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hM))
    apply sum_le_sum
    intro E _
    split
    next h =>
      rcases hdone E h.1 with he | ⟨i,hi,hl⟩
      · exact he.symm.le
      · exact (disjoint_left.mp h.2 hi (mem_filter.mpr ⟨mem_univ _,hl⟩)).elim
    next => exact (hw.range E).1

#print axioms Chow.Deg.saturate
end
end Chow.Deg
