import QFinalTarget
import ChowCompression

/-! Pointwise and numerical estimates for the detecting polynomial. -/
namespace Chow.Q.Detector
noncomputable section
open Finset

private theorem kept {P t w T : ℝ} (ht : 1 ≤ t) (hw : 0 ≤ w)
    (h : (|P/t| ≤ 1 → T = P/t) ∧ (1 ≤ P/t → 1 ≤ T) ∧ (P/t ≤ -1 → T ≤ -1)) :
    (if t ≤ |P| then w else 0) ≤ sgn P * w * T := by
  have ht0 : 0 < t := by linarith
  by_cases hh : t ≤ |P|
  · rw [if_pos hh, sgn]
    split
    · next hp =>
      rw [abs_of_neg hp] at hh
      have hneg := h.2.2 ((div_le_iff₀ ht0).mpr (by linarith))
      linarith only [mul_le_mul_of_nonneg_left hneg hw]
    · next hp =>
      rw [abs_of_nonneg (not_lt.mp hp)] at hh
      rw [one_mul]
      exact le_mul_of_one_le_right hw (h.2.1 ((le_div_iff₀ ht0).mpr (by linarith)))
  · have hs : |P/t| ≤ 1 := by
      rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, one_mul]
      exact le_of_not_ge hh
    rw [if_neg hh, h.1 hs, sgn]
    split
    · next hp =>
      rw [neg_one_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hw)
        (div_nonpos_of_nonpos_of_nonneg hp.le ht0.le)
    · next hp =>
      rw [one_mul]
      exact mul_nonneg hw (div_nonneg (not_lt.mp hp) ht0.le)

private theorem large_residual {B R : ℝ} (hB : 4 ≤ B) (hR : B^24 < |R| + 1) :
    1 + |R| + B^28 ≤ R^2 / B^14 := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have hr : B^23 ≤ |R| := by
    rw [show B^24 = B^23 * B by ring] at hR
    linarith only [hR, one_le_pow₀ hb (n := 23),
      mul_le_mul_of_nonneg_left hB (show 0 ≤ B^23 by positivity)]
  have hc : (2 + B^5) * B^14 ≤ |R| := by
    have h5 : 2 + B^5 ≤ B^6 := by
      rw [show B^6 = B^5 * B by ring]
      linarith only [one_le_pow₀ hb (n := 5),
        mul_le_mul_of_nonneg_left hB (show 0 ≤ B^5 by positivity)]
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb (show 6+14 ≤ 23 by decide)).trans hr
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2 + B^5) * |R|) * B^14 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h28 : B^28 ≤ B^5 * |R| := by
        rw [show B^28 = B^5 * B^23 by ring]
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      linarith only [h28, (one_le_pow₀ hb).trans hr]
    _ = ((2 + B^5) * B^14) * |R| := mul_right_comm _ _ _
    _ ≤ |R| * |R| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = _ := by rw [← sq, sq_abs]

/-- Outside the hull the full cost is charged to its small weight. Very large
residuals are instead charged to the second moment everywhere. -/
theorem pointwise {B P t w R p q : ℝ} {H : Prop} [Decidable H]
    (hB : 4 ≤ B) (ht : 1 ≤ t) (hw : 0 ≤ w ∧ w ≤ 1) (hq : |q| ≤ B^28)
    (he : H → P/t = R + p)
    (hclip : (|p| ≤ B^24 → q = p) ∧ (B^24 ≤ p → B^24 ≤ q) ∧
      (p ≤ -(B^24) → q ≤ -(B^24))) :
    (if t ≤ |P| then w else 0) ≤ sgn P * w * (R + q) +
      B^30 * (if H then 0 else w) + R^2 / B^14 := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have hout : 0 ≤ B^30 * (if H then 0 else w) :=
    mul_nonneg (by positivity) (by split; exact le_rfl; exact hw.1)
  have htail : 0 ≤ R^2 / B^14 := by positivity
  have hraw : (if t ≤ |P| then w else 0) ≤
      sgn P * w * (R + q) + w * (1 + |R| + B^28) := by
    have h₀ : (if t ≤ |P| then w else 0) ≤ w := by split; exact le_rfl; exact hw.1
    have hs : |sgn P| = 1 := by unfold sgn; split <;> norm_num
    have h₁ : -(sgn P * w * (R + q)) ≤ w * (|R| + B^28) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hw.1]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le R q).trans (add_le_add le_rfl hq)) hw.1
    linarith only [h₀, h₁]
  by_cases hR : |R| + 1 ≤ B^24
  · by_cases hh : H
    · have hkeep := clipped_sum hR hclip
      rw [← he hh] at hkeep
      exact (kept ht hw.1 hkeep).trans ((le_add_of_nonneg_right hout).trans
        (le_add_of_nonneg_right htail))
    · have hbig : 1 + |R| + B^28 ≤ B^30 := by
        have h₂ : 4 * B^28 ≤ B^29 := by
          rw [show B^29 = B * B^28 by ring]
          exact mul_le_mul_of_nonneg_right hB (by positivity)
        linarith only [hR, h₂, pow_le_pow_right₀ hb (show 24 ≤ 28 by decide),
          pow_le_pow_right₀ hb (show 29 ≤ 30 by decide), show 0 ≤ B^28 by positivity]
      rw [if_neg hh]
      linarith only [hraw, mul_le_mul_of_nonneg_left hbig hw.1, htail]
  · have hcost : w * (1 + |R| + B^28) ≤ R^2 / B^14 :=
      (mul_le_of_le_one_left (by positivity) hw.2).trans (large_residual hB (not_le.mp hR))
    linarith only [hraw, hcost, hout]

theorem square_bound {B R q : ℝ} (hq : |q| ≤ B^28) :
    (R + q)^2 ≤ 2 * R^2 + 2 * B^56 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs, ← pow_mul, show 28 * (2 : ℕ) = 56 by decide] at h
  nlinarith only [h, sq_nonneg (R-q)]

theorem norm_budget {B : ℝ} (hB : 4 ≤ B) : 2 * B^6 + 2 * B^56 ≤ B^60 := by
  have hb : 1 ≤ B := by linarith
  have h : 4 * B^56 ≤ B^57 := by
    rw [show B^57 = B * B^56 by ring]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  linarith only [h, pow_le_pow_right₀ hb (show 6 ≤ 56 by decide),
    pow_le_pow_right₀ hb (show 57 ≤ 60 by decide)]

theorem scales {L s : ℕ} (hL : 1000 ≤ L) (hs : s ≤ L) :
    4 ≤ room L s ∧ 1 / room L s ≤ err (8 * level L s) ∧
    err (level L (s+1)) ≤ 1 / (room L s)^32 ∧
    err (level L (L+1)) ≤ 1 / (room L s)^32 := by
  have hc : 0 < cost L := Nat.mul_pos (by omega) (by omega)
  have hb : 0 < 2^60 * cost L := by positivity
  have hp : 0 < level L s := by unfold level; positivity
  have hhigh : 8 * level L s ≤ allowance L s :=
    Nat.mul_le_mul_right _ ((show 8 ≤ 2^45 by decide).trans (Nat.le_mul_of_pos_right _ hc))
  have hout : allowance L s * 32 ≤ level L (s+1) := by
    calc
      _ = (2^45 * 32 * cost L) * level L s := by unfold allowance; ac_rfl
      _ ≤ (2^60 * cost L) * level L s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by unfold level; rw [pow_succ (2^60 * cost L) s]; ac_rfl
  have hlast : allowance L s * 32 ≤ level L (L+1) :=
    hout.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.succ_le_succ hs)))
  unfold err room
  rw [← pow_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (show (4 : ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hhigh)
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hout)
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hlast)

theorem correlation {B b : ℝ} (hB : 4 ≤ B)
    (h : 1 / B ≤ b + B^30 * (2 * (1 / B^32)) + B^6 / B^14) :
    1 / B^2 ≤ b := by
  have hb : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have h₁ : B^30 * (2 * (1 / B^32)) = 2 * (1 / B^2) := by
    field_simp
  have h₂ : B^6 / B^14 ≤ 1 / B^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hb (by decide)
  have h₃ : 4 * (1 / B^2) ≤ 1 / B := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hp, one_mul, sq]
    exact mul_le_mul_of_nonneg_right hB hp.le
  linarith only [h, h₁, h₂, h₃]

theorem conclude {B b δ E : ℝ} (hB : 4 ≤ B) (hb : 1 / B^2 ≤ b)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / B^32) (he : E ≤ B^60) :
    0 < b ∧ δ^2 * E ≤ b^2 := by
  have hp : 0 < B := by linarith
  refine ⟨lt_of_lt_of_le (by positivity) hb, ?_⟩
  calc
    _ ≤ δ^2 * B^60 := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ ≤ (1 / B^32)^2 * B^60 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' 2) (by positivity)
    _ = (1 / B^2)^2 := by field_simp
    _ ≤ b^2 := pow_le_pow_left₀ (by positivity) hb _

end
end Chow.Q.Detector
