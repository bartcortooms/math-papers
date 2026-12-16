import SmallDiff
import SmallPair
import DLKernel
import DLScalar

/-! Clipping changes the signed kernel by a controlled amount. The rest
has the two original quadratic budgets. -/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def overhead (w D : ℕ) (t : ℝ) : ℝ :=
  ((2*w+1:ℕ):ℝ) * (2:ℝ)^(3*D) * t

def band (a b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ)
    (w d : ℕ) (S : Finset α) : ℝ :=
  ∑ h ∈ (range (2*w+1)).erase 0,
    if d < S.card ∧ S.card ≤ 2*d+2*w then piece a b φ h S else 0

private theorem band_bound (a b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ)
    (w d : ℕ) (u : ℝ) (hw : 1 ≤ w) (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (hu : 0 < u)
    (ha : budgetOf a d (2*d+2*w) w 1) (hb : budgetOf b d (2*d+2*w) w u)
    (hf : ∀ h, h ≤ 2*w → ∀ j, |diff φ h j| ≤ (2*harm (2*w)/d)^h * (h.factorial : ℝ)) :
    |∑ S, band a b φ w d S| ≤ u := by
  obtain ⟨z,hz,hz'⟩ := scalar w d hw hd
  unfold band
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right hz' hu.le
  rw [one_mul, sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  exact pairOf a b d (2*d+2*w) w i u z hz hu ha hb φ _
    (hf i (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)))

private theorem flat_diff (φ : ℕ → ℝ) (d : ℕ) (hl : ∀ j, j ≤ d → φ j = 1)
    (h j : ℕ) (hh : h ≠ 0) (hj : j ≤ d) : diff φ h j = 0 := by
  induction h generalizing j with
  | zero => contradiction
  | succ h ih =>
    rw [diff]
    by_cases hz : h = 0
    · simp [hz, diff, hl j hj, hl (j-1) (by omega)]
    rw [ih _ hz (by omega), ih _ hz hj, sub_zero]

private theorem clip_piece (a a' b : Finset α → Finset α → ℝ) (φ : ℕ → ℝ)
    (w d : ℕ) (S : Finset α) (t E : ℝ) (hs : S.card ≤ 2*d+2*w)
    (hp : ∀ j, |φ j| ≤ 1) (hl : ∀ j, j ≤ d → φ j = 1)
    (ha : ∀ A, |a A S - a' A S| ≤ t) (hb : ∀ B, |b B S| ≤ E)
    (hz : a' ∅ S * b ∅ S = 0) :
    |(∑ h ∈ range (2*w+1), piece a b φ h S) - band a' b φ w d S| ≤
        overhead w (2*d+2*w) t * E := by
  have he : band a' b φ w d S = ∑ h ∈ range (2*w+1), piece a' b φ h S := by
    rw [← add_sum_erase _ _ (show 0 ∈ range (2*w+1) by simp), piece_zero, mul_assoc,
        hz, mul_zero, zero_add]
    apply sum_congr rfl
    intro h hh
    by_cases hS : d < S.card
    · simp [hS, hs]
    · have hdiff := flat_diff φ d hl h S.card (mem_erase.mp hh).1 (by omega)
      simp [hS, piece, hdiff]
  rw [he, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _h ∈ range (2*w+1), (2:ℝ)^(3*(2*d+2*w))*t*E :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h hh =>
        piece_error a a' b φ h _ S t E hs (by have := mem_range.mp hh; omega) hp ha hb)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; unfold overhead; ring

theorem clipped_residual (P Q : Bits α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (w d : ℕ) (u t : ℝ) (hw : 1 ≤ w)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (hu : 0 < u) (ht : 0 ≤ t)
    (hT : ∀ x, (T x).card ≤ w)
    (a' : Finset α → Finset α → ℝ) (E : Finset α → ℝ)
    (ha : budgetOf a' d (2*d+2*w) w 1)
    (hc : budget Q fair T c d (2*d+2*w) w u)
    (hclose : ∀ A S, |fc P fair (masked T b A) S - a' A S| ≤ t)
    (he : ∀ B S, |fc Q fair (masked T c B) S| ≤ E S)
    (hz : ∀ S : Finset α, S.Nonempty → S.card ≤ 2*d+2*w →
      a' ∅ S * fc Q fair c S = 0)
    (φ : ℕ → ℝ) (hl : ∀ j, j ≤ d → φ j = 1) (hh : ∀ j, 2*d < j → φ j = 0)
    (hf : ∀ h, h ≤ 2*w → ∀ j, |diff φ h j| ≤ (2*harm (2*w)/d)^h * (h.factorial : ℝ)) :
    |(∑ S, atom P Q fair T b c φ S) - (∑ x, P x * b x) * (∑ y, Q y * c y)| ≤
      u + overhead w (2*d+2*w) t * (∑ S, if S.card ≤ 2*d+2*w then E S else 0) := by
  let a := fun A => fc P fair (masked T b A)
  let q := fun B => fc Q fair (masked T c B)
  let v := atom P Q fair T b c φ
  have hp (j : ℕ) : |φ j| ≤ 1 := by simpa [diff] using hf 0 (Nat.zero_le _) j
  have h0 : v ∅ = (∑ x, P x * b x) * (∑ y, Q y * c y) := by
    unfold v
    rw [no_cut _ _ _ _ _ _ _ _ (fun j hj => hl j (by simp at hj; omega))]
    simp [fc, char]
  rw [← h0]
  have err (S : Finset α) :
      |(v S - (if S = ∅ then v ∅ else 0)) - band a' q φ w d S| ≤
        overhead w (2*d+2*w) t * (if S.card ≤ 2*d+2*w then E S else 0) := by
    by_cases hS : S = ∅
    · subst S
      have en := (abs_nonneg _).trans (he ∅ ∅)
      simp only [↓reduceIte, sub_self, band, card_empty, Nat.not_lt_zero, false_and,
        sum_const_zero, abs_zero, Nat.zero_le]
      unfold overhead
      positivity
    rw [if_neg hS, sub_zero]
    by_cases hs : S.card ≤ 2*d+2*w
    · rw [if_pos hs]
      have hex : v S = ∑ h ∈ range (2*w+1), piece a q φ h S :=
        expand_one P Q fair T b c w hT φ S
      rw [hex]
      apply clip_piece a a' q φ w d S t (E S) hs hp hl (fun A => hclose A S)
        (fun B => he B S)
      have qe : q ∅ = fc Q fair c := by simp [q, show masked T c ∅ = c by ext x; simp [masked]]
      rw [qe]
      exact hz S (nonempty_iff_ne_empty.mpr hS) hs
    · have vh : v S = 0 := by
        apply sum_eq_zero
        intro x _
        apply sum_eq_zero
        intro y _
        have hcard := card_union_le (T x) (T y)
        have hdif := le_card_sdiff (t := S) (s := T x ∪ T y)
        rw [hh _ (by have := hT x; have := hT y; omega)]
        ring
      simp [vh, band, hs]
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun S _ => err S))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at hsum
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hsum
  have hb := band_bound a' q φ w d u hw hd hu ha hc hf
  have tri := abs_sub_le ((∑ S, v S) - v ∅) (∑ S, band a' q φ w d S) 0
  rw [sub_zero, sub_zero] at tri
  exact tri.trans ((add_le_add hsum hb).trans (le_of_eq (add_comm _ _)))

end
end DL
