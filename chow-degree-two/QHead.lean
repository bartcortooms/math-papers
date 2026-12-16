import QHeadCopies

/-! One set of exceptional coordinates for all cuts, by directed edge capacities. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

theorem two_copies : TwoCopies := CopiesProof.copies

namespace HeadProof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Process the edges of a finite set one at a time. At each step fill the
edge or exhaust one of its two capacities. -/
private theorem greedy (R : ℕ) (M : ι → ι → ℝ) (S : Finset (ι × ι)) :
    ∃ w : ι → ι → ℝ, capacity R M w ∧
      ∀ i j, (i,j) ∈ S → ((R:ℝ) ≤ ∑ y, w i y) ∨ ((R:ℝ) ≤ ∑ x, w x j) ∨
        w i j = (M i j)^2 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ?_, by simp⟩
    simp [capacity, sq_nonneg]
  | @insert e S _ ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨w, hw, hs⟩ := ih
    let a := (R:ℝ) - ∑ y, w i y
    let b := (R:ℝ) - ∑ x, w x j
    let d := (M i j)^2 - w i j
    let t := min a (min b d)
    have ht : 0 ≤ t := le_min (sub_nonneg.mpr (hw.2.1 i))
      (le_min (sub_nonneg.mpr (hw.2.2 j)) (sub_nonneg.mpr (hw.1 i j).2))
    have ha : t ≤ a := min_le_left _ _
    have hb : t ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    have hd : t ≤ d := (min_le_right _ _).trans (min_le_right _ _)
    let u (x y : ι) := w x y + if x = i ∧ y = j then t else 0
    have hrow (x : ι) : (∑ y, u x y) = (∑ y, w x y) + if x = i then t else 0 := by
      rw [show (∑ y, u x y) = _ from sum_add_distrib]
      by_cases h : x = i <;> simp [h]
    have hcol (y : ι) : (∑ x, u x y) = (∑ x, w x y) + if y = j then t else 0 := by
      rw [show (∑ x, u x y) = _ from sum_add_distrib]
      by_cases h : y = j <;> simp [h]
    have hu : capacity R M u := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y
        by_cases h : x = i ∧ y = j
        · obtain ⟨rfl,rfl⟩ := h
          simp only [u, and_self, if_true]
          exact ⟨add_nonneg (hw.1 _ _).1 ht, add_le_of_le_sub_left hd⟩
        · simpa only [u, if_neg h, add_zero] using hw.1 x y
      · intro x
        rw [hrow]
        split
        · subst x
          exact add_le_of_le_sub_left ha
        · simpa using hw.2.1 x
      · intro y
        rw [hcol]
        split
        · subst y
          exact add_le_of_le_sub_left hb
        · simpa using hw.2.2 y
    refine ⟨u, hu, ?_⟩
    intro x y hxy
    rw [hrow, hcol]
    rcases mem_insert.mp hxy with he | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp only [u, and_self, if_true]
      by_cases h₁ : a ≤ min b d
      · left
        rw [show t = a from min_eq_left h₁]
        unfold a
        linarith
      · have htt : t = min b d := min_eq_right (not_le.mp h₁).le
        rw [htt]
        right
        rcases le_total b d with h₂ | h₂
        · left
          rw [min_eq_left h₂]
          unfold b
          linarith
        · right
          rw [min_eq_right h₂]
          unfold d
          ring
    · rcases hs x y h with hx | hy | hwxy
      · exact Or.inl (hx.trans (le_add_of_nonneg_right (by split; exacts [ht, le_rfl])))
      · exact Or.inr (Or.inl (hy.trans
          (le_add_of_nonneg_right (by split; exacts [ht, le_rfl]))))
      · right
        right
        apply le_antisymm (hu.1 x y).2
        rw [← hwxy]
        exact le_add_of_nonneg_right (by split; exacts [ht, le_rfl])

omit [DecidableEq ι] in
private theorem cut_capacity (R : ℕ) (M w : ι → ι → ℝ) (hw : capacity R M w)
    (m : Cube ι) : capacity R (onCut M m) (onCut w m) := by
  have h (x y : ι) : onCut w m x y ≤ w x y := by
    unfold onCut
    split
    · exact le_rfl
    · exact (hw.1 x y).1
  refine ⟨?_, fun x => (sum_le_sum fun y _ => h x y).trans (hw.2.1 x),
    fun y => (sum_le_sum fun x _ => h x y).trans (hw.2.2 y)⟩
  intro x y
  unfold onCut
  split
  · exact hw.1 x y
  · simp

open AntiProof in
private theorem cut_average (w : ι → ι → ℝ) (hdiag : ∀ i, w i i = 0) (i j : ι) :
    (Fintype.card (Cube ι):ℝ) * w i j =
      4 * (∑ m : Cube ι, onCut w m i j) := by
  let F (m : Cube ι) := onCut w m i j
  have hpoint (m : Cube ι) :
      w i j = F m + F (toggle i m) + F (toggle j m) + F (toggle i (toggle j m)) := by
    by_cases h : i = j
    · subst j
      simp [F, onCut, hdiag]
    · cases hi : m i <;> cases hj : m j <;>
        simp [F, onCut, toggle, hi, hj, h, Ne.symm h]
  have h := sum_congr (s₁ := (univ : Finset (Cube ι))) rfl (fun m _ => hpoint m)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, (toggle_bij j).sum_comp (fun m => F (toggle i m)),
    (toggle_bij i).sum_comp F, (toggle_bij j).sum_comp F] at h
  change _ = 4 * (∑ m, F m)
  linarith only [h]

private theorem total_mass (R : ℕ) (w : ι → ι → ℝ) (hdiag : ∀ i, w i i = 0)
    (hcut : ∀ m : Cube ι, (∑ i, ∑ j, onCut w m i j) ≤ (R:ℝ)^6) :
    (∑ i, ∑ j, w i j) ≤ 4 * (R:ℝ)^6 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Cube ι) by positivity)
  calc
    _ = ∑ i, ∑ j, 4 * (∑ m : Cube ι, onCut w m i j) := by
      simp only [mul_sum (a := (Fintype.card (Cube ι):ℝ)), cut_average w hdiag]
    _ = 4 * ∑ m : Cube ι, ∑ i, ∑ j, onCut w m i j := by
      simp only [← mul_sum]
      rw [sum_comm (s := (univ : Finset (Cube ι)))]
      congr 1
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 4 * ∑ _m : Cube ι, (R:ℝ)^6 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => hcut m) (by norm_num)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

private theorem build_head (R : ℕ) (hR : 2^30 ≤ R) (M : ι → ι → ℝ) (hM : valid M)
    (hcross : ∀ m, crosses R (onCut M m)) (rect : Rectangular) :
    ∃ H : Finset ι, (H.card:ℝ) ≤ 8 * (R:ℝ)^6 ∧
      (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, (M i j)^2) ≤ 8 * (R:ℝ)^6 := by
  obtain ⟨w,hw,hfull⟩ := greedy R M univ
  have hdiag (i : ι) : w i i = 0 := by
    apply le_antisymm _ (hw.1 i i).1
    exact (hw.1 i i).2.trans (by simp [hM.1 i])
  have hm := total_mass R w hdiag fun m =>
    rect ι R (onCut M m) (onCut w m) hR (hcross m) (cut_capacity R M w hw m)
  let s (i : ι) := (∑ j, w i j) + ∑ j, w j i
  let H := univ.filter (fun i => (R:ℝ) ≤ s i)
  have hr (i : ι) : 0 ≤ ∑ j, w i j := sum_nonneg fun j _ => (hw.1 i j).1
  have hc (j : ι) : 0 ≤ ∑ i, w i j := sum_nonneg fun i _ => (hw.1 i j).1
  have height : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hf (i : ι) (hi : i ∈ Hᶜ) : ¬ (R:ℝ) ≤ s i :=
    fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine ⟨H, ?_, ?_⟩
  · calc
      (H.card:ℝ) = ∑ _i ∈ H, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ H, s i := sum_le_sum fun i hi => height.trans (mem_filter.mp hi).2
      _ ≤ ∑ i, s i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => add_nonneg (hr i) (hc i))
      _ ≤ _ := by
        unfold s
        rw [sum_add_distrib, sum_comm (f := fun i j => w j i)]
        linarith only [hm]
  · calc
      _ = ∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, w i j := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rcases hfull i j (mem_univ _) with hr' | hc' | h
        · exact False.elim (hf i hi (hr'.trans (le_add_of_nonneg_right (hc i))))
        · exact False.elim (hf j hj (hc'.trans (le_add_of_nonneg_left (hr j))))
        · exact h.symm
      _ ≤ ∑ i ∈ Hᶜ, ∑ j, w i j := sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (hw.1 i j).1
      _ ≤ ∑ i, ∑ j, w i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => hr i)
      _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end HeadProof

theorem head : TwoCopies → Rectangular → Head := by
  intro copies rect ι _ _ c a M L hL hM hp
  have hR : 2^30 ≤ (2:ℕ)^(100*L) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hcross := copies ι c a M L hL hM hp
  obtain ⟨H, hcard, htail⟩ := HeadProof.build_head _ hR M hM hcross rect
  have hscale : 8 * (((2:ℕ)^(100*L):ℕ):ℝ)^6 ≤ (2:ℝ)^(800*L) := by
    push_cast
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨H, by exact_mod_cast hcard.trans hscale, htail.trans hscale⟩

#print axioms two_copies
#print axioms head

end
end Chow.Q
