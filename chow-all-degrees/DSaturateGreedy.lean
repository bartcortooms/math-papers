import DTailTarget

/-!
Pack hyperedge mass subject to unit vertex capacities. At each step the
most loaded vertex of the new edge limits the possible increase. Every
edge left below its full mass must meet a saturated vertex.
-/
namespace Chow.Deg.Saturation
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def load (w : Finset ι → ℝ) (i : ι) : ℝ := ∑ E, if i ∈ E then w E else 0

structure Packing (t : ℕ) (a w : Finset ι → ℝ) : Prop where
  range : ∀ E, 0 ≤ w E ∧ w E ≤ (a E)^2
  size : ∀ E, E.card ≠ t+1 → w E = 0
  capacity : ∀ i, load w i ≤ 1

private lemma increase (w : Finset ι → ℝ) (E : Finset ι) (δ : ℝ) (i : ι) :
    load (fun A => w A + if A = E then δ else 0) i =
      load w i + if i ∈ E then δ else 0 := by
  have he (A : Finset ι) : (if i ∈ A then w A + (if A = E then δ else 0) else 0) =
      (if i ∈ A then w A else 0) + (if A = E then (if i ∈ E then δ else 0) else 0) := by
    by_cases h : A = E
    · subst A
      by_cases hi : i ∈ E <;> simp [hi]
    · simp [h]
  simp only [load, he, sum_add_distrib, Fintype.sum_ite_eq']

private lemma greedy_aux (t : ℕ) (a : Finset ι → ℝ) (S : Finset (Finset ι)) :
    (∀ E ∈ S, E.card = t+1) →
    ∃ w : Finset ι → ℝ, Packing t a w ∧
      ∀ E ∈ S, w E = (a E)^2 ∨ ∃ i ∈ E, 1 ≤ load w i := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro E
      exact ⟨le_rfl, sq_nonneg _⟩
    · exact fun _ _ => rfl
    · simp [load]
    · simp
  | @insert E S _ ih =>
    intro hsize
    have hc := hsize E (mem_insert_self _ _)
    have hne : E.Nonempty := card_pos.mp (by omega)
    obtain ⟨w, hw, hdone⟩ := ih (fun A ha => hsize A (mem_insert_of_mem ha))
    obtain ⟨i, hi, hmax⟩ := exists_max_image E (load w) hne
    let δ := min ((a E)^2 - w E) (1 - load w i)
    let u (A : Finset ι) := w A + if A = E then δ else 0
    have hδ : 0 ≤ δ :=
      le_min (sub_nonneg.mpr (hw.range E).2) (sub_nonneg.mpr (hw.capacity i))
    have hadd (j : ι) : load u j = load w j + if j ∈ E then δ else 0 :=
      increase w E δ j
    have hmono (A : Finset ι) : w A ≤ u A :=
      le_add_of_nonneg_right (by split; exacts [hδ, le_rfl])
    have hu : Packing t a u := by
      constructor
      · intro A
        refine ⟨(hw.range A).1.trans (hmono A), ?_⟩
        by_cases he : A = E
        · subst A
          simp only [u, if_true]
          exact add_le_of_le_sub_left (min_le_left _ _)
        · simpa only [u, if_neg he, add_zero] using (hw.range A).2
      · intro A ha
        have hne : A ≠ E := fun he => ha (he.symm ▸ hc)
        simp [u, hne, hw.size A ha]
      · intro j
        rw [hadd]
        by_cases hj : j ∈ E
        · rw [if_pos hj]
          exact add_le_of_le_sub_left
            ((min_le_right _ _).trans (sub_le_sub_left (hmax j hj) 1))
        · simpa [hj] using hw.capacity j
    refine ⟨u, hu, ?_⟩
    intro A ha
    rcases mem_insert.mp ha with he | hs
    · subst A
      rcases le_total ((a E)^2 - w E) (1 - load w i) with h | h
      · left
        simp only [u, if_true, show δ = _ from min_eq_left h]
        ring
      · right
        refine ⟨i, hi, ?_⟩
        rw [hadd, if_pos hi, show δ = _ from min_eq_right h]
        linarith
    · rcases hdone A hs with h | ⟨j,hj,h⟩
      · exact Or.inl (le_antisymm (hu.range A).2 (h.symm.le.trans (hmono A)))
      · right
        refine ⟨j, hj, h.trans ?_⟩
        rw [hadd]
        exact le_add_of_nonneg_right (by split; exacts [hδ, le_rfl])

theorem greedy (t : ℕ) (a : Finset ι → ℝ) :
    ∃ w : Finset ι → ℝ, Packing t a w ∧
      ∀ E : Finset ι, E.card = t+1 → w E = (a E)^2 ∨ ∃ i ∈ E, 1 ≤ load w i := by
  obtain ⟨w,hw,hdone⟩ := greedy_aux t a (univ.filter fun E => E.card = t+1)
    (fun _ h => (mem_filter.mp h).2)
  exact ⟨w,hw, fun E h => hdone E (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem load_total {t : ℕ} {a w : Finset ι → ℝ} (hw : Packing t a w) :
    ∑ i, load w i = ((t:ℝ)+1) * ∑ E, w E := by
  unfold load
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro E _
  rw [sum_ite_mem_eq, sum_const, nsmul_eq_mul]
  by_cases h : E.card = t+1
  · simp [h]
  · simp [hw.size E h]

end
end Chow.Deg.Saturation
