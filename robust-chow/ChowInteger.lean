import ChowWeightTarget
import ChowAffine
import ChowScale

/-! From small-error score compression and rounding to integer affine weights. -/
namespace Chow
noncomputable section
open Finset Affine

open Classical in
private def mark (p : Prop) : ℝ := if p then 1 else 0

private lemma mark_nonnegative (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

private lemma mark_le {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · simp [mark, hp, h hp]
  · simpa [mark, hp] using mark_nonnegative q

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma three_errors (p q r s : Cube ι → Prop)
    (h : ∀ x, ¬q x → ¬r x → ¬s x → ¬p x) :
    prob p ≤ prob q + prob r + prob s := by
  have hpt (x : Cube ι) : mark (p x) ≤ mark (q x) + mark (r x) + mark (s x) := by
    by_cases hq : q x
    · exact (mark_le (fun _ => hq)).trans
        ((le_add_of_nonneg_right (mark_nonnegative _)).trans
          (le_add_of_nonneg_right (mark_nonnegative _)))
    by_cases hr : r x
    · exact (mark_le (fun _ => hr)).trans
        ((le_add_of_nonneg_left (mark_nonnegative _)).trans
          (le_add_of_nonneg_right (mark_nonnegative _)))
    by_cases hs : s x
    · exact (mark_le (fun _ => hs)).trans
        (le_add_of_nonneg_left (add_nonneg (mark_nonnegative _) (mark_nonnegative _)))
    simp [mark, hq, hr, hs, h x hq hr hs]
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun x _ => hpt x))
    (show (0 : ℝ) ≤ Fintype.card (Cube ι) by positivity)
  simp only [sum_add_distrib, add_div] at hsum
  exact hsum

lemma stable_sign {a b c M : ℝ} (hM : 0 < M) (ha : 1 ≤ |a|)
    (hb : (1 ≤ a → 1 ≤ b) ∧ (a ≤ -1 → b ≤ -1)) (hδ : |b - c / M| < 1) :
    sgn a = sgn c := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hδ
  unfold sgn
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    have hc : 0 < c := by
      simpa using (lt_div_iff₀ hM).mp (show 0 < c / M by linarith [hb.1 ha])
    rw [if_neg h.not_gt, if_neg hc.le.not_gt]
  · rw [abs_of_nonpos h] at ha
    have hc : c < 0 := by
      simpa using (div_lt_iff₀ hM).mp
        (show c / M < 0 by linarith [hb.2 (by linarith)])
    rw [if_pos (show a < 0 by linarith), if_pos hc]

/-- Ties after rounding are charged to the perturbation or exceptional events. -/
theorem integer_homogeneous (comp : Compression) (rounding : Rounding)
    (a : ι → ℝ) (L : ℕ) (hL : 1000 ≤ L) (hne : ∀ x, lin a x ≠ 0) :
    ∃ w : ι → ℤ,
      (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 1) * (L : ℝ)^(250*L) ∧
      prob (fun x => sgn (lin a x) ≠ sgn (lin (fun i => (w i : ℝ)) x)) ≤ 3 * err L := by
  obtain ⟨a', hclosed, hopen, hsign⟩ := scale_exists ι a L hL hne
  obtain ⟨b, bad, hb, hbad, hcomp⟩ := comp ι a' L hL hclosed
  obtain ⟨w, M, hM, hw, hpert⟩ := rounding ι b L hL hb
  have he : prob bad ≤ err L := by
    have hl : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    apply hbad.trans
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by norm_num) hl L).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  refine ⟨w, hw, ?_⟩
  refine (three_errors _ (fun x => |lin a' x| < 1) bad
    (fun x => 1 ≤ |lin b x - lin (fun i => (w i : ℝ)) x / M|) ?_).trans ?_
  · intro x hx hgood hclose hdiff
    apply hdiff
    rw [← hsign x]
    exact stable_sign hM (not_lt.mp hx) (hcomp x hgood).2 (not_le.mp hclose)
  · linarith only [hopen, he, hpert]

/-- Restricting the fresh bit to its positive face costs at most a factor of two.
This avoids any assumption that the rounded classifier is odd. -/
theorem positive_face (p : Cube ι → Prop) (q : Cube (Option ι) → Prop)
    (h : ∀ x, p x → q (pair true x)) : prob p ≤ 2 * prob q := by
  have hs : (∑ y, mark (q y)) = ∑ z : Bool, ∑ x, mark (q (pair z x)) := by
    rw [← Fintype.sum_prod_type' (fun z x => mark (q (pair z x)))]
    exact Fintype.sum_equiv Affine.split _ _ fun y =>
      congrArg (fun u => mark (q u)) (Affine.split.symm_apply_apply y).symm
  have hle : (∑ x, mark (p x)) ≤ ∑ y, mark (q y) := by
    rw [hs]
    exact (sum_le_sum (fun x _ => mark_le (h x))).trans
      (single_le_sum (f := fun z => ∑ x, mark (q (pair z x)))
        (fun _ _ => sum_nonneg (fun _ _ => mark_nonnegative _)) (mem_univ true))
  unfold prob avg
  rw [Fintype.card_congr (Affine.split (ι := ι)), Fintype.card_prod, Nat.cast_mul,
    Fintype.card_bool, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem face_score (a : Option ι → ℝ) (x : Cube ι) :
    lin a (pair true x) = lin (fun i => a (some i)) x + a none := by
  rw [lin, Fintype.sum_option]
  simp [lin, pair, bit, zi, add_comm]

theorem integer_core : Compression → Rounding → IntegerWeights := by
  intro comp rounding ι inst dec a t L hL
  obtain ⟨s, _, hne, hsign⟩ := strict_threshold a t
  obtain ⟨w, hsize, herr⟩ := integer_homogeneous comp rounding (weights a s) L hL
    (lin_weights_ne a s hne)
  refine ⟨fun i => w (some i), -w none, ?_, ?_⟩
  · rw [Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      add_assoc, one_add_one_eq_two] at hsize
    rwa [Int.cast_neg, neg_sq]
  · refine (positive_face _
      (fun y => sgn (lin (weights a s) y) ≠ sgn (lin (fun i => (w i : ℝ)) y)) ?_).trans ?_
    · intro x hx
      rw [face_score, face_score]
      simp only [weights, ← sub_eq_add_neg, hsign]
      simpa only [Int.cast_neg, sub_neg_eq_add] using hx
    · have he : 0 ≤ err L := by unfold err; positivity
      linarith only [he, herr]

#print axioms integer_homogeneous
#print axioms integer_core

end
end Chow
