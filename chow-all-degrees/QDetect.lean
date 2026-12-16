import QDetectScalar
import QPair

/-! Build a quadratic test by truncating the coefficients of the integer features. -/

namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

namespace Detector

private theorem digital_bound {θ : Type} [Fintype θ] {B : ℝ} (hB : 4 ≤ B)
    {U b : θ → ℝ} (hb : ∀ j, 1 ≤ b j)
    (hcount : ((Fintype.card θ : ℝ) + 1)^Fintype.card θ ≤ B)
    (hprod : (∏ j, b j) ≤ B)
    (hU : ∀ j, |U j| ≤ B^24 * ((Fintype.card θ : ℝ) + 1)^Fintype.card θ * ∏ j, b j)
    (z : θ → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ b j) :
    |∑ j, (z j : ℝ) * U j| ≤ B^28 := by
  have hp : 0 < B := by linarith
  have hc : (Fintype.card θ : ℝ) ≤ B := by
    by_cases hn : Fintype.card θ = 0
    · simpa only [hn, Nat.cast_zero] using hp.le
    have h₁ : 1 ≤ (Fintype.card θ : ℝ) + 1 := by simp
    exact (le_add_of_nonneg_right zero_le_one).trans ((le_self_pow₀ h₁ hn).trans hcount)
  have hbj (j) : b j ≤ B := by
    have hm (i) : max (b i) 1 = b i := max_eq_left (hb i)
    exact (show b j ≤ ∏ i, b i by simpa only [hm] using le_prod_max_one (mem_univ j) b).trans hprod
  have hu (j) : |U j| ≤ B^26 := by
    apply (hU j).trans
    calc
      _ ≤ B^24 * B * B := mul_le_mul
        (mul_le_mul_of_nonneg_left hcount (by positivity)) hprod
        (prod_nonneg fun i _ => zero_le_one.trans (hb i)) (by positivity)
      _ = _ := by ring
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : θ, B * B^26 := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((hz j).trans (hbj j)) (hu j) (abs_nonneg _) hp.le
    _ = (Fintype.card θ : ℝ) * (B * B^26) := by simp
    _ ≤ B * (B * B^26) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = B^28 := by ring

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma avg_mono {f g : Cube ι → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

private lemma avg_const (c : ℝ) : avg (fun _ : Cube ι => c) = c := by
  simp [avg]

private lemma avg_div (f : Cube ι → ℝ) (c : ℝ) :
    avg (fun x => f x / c) = avg f / c := by
  rw [avg, avg, ← sum_div, div_right_comm]

private lemma mean_le {f g : Cube ι → Cube κ → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean2 f ≤ mean2 g :=
  avg_mono fun x => avg_mono (h x)

private lemma mean_add (f g : Cube ι → Cube κ → ℝ) :
    mean2 (fun x y => f x y + g x y) = mean2 f + mean2 g := by
  simp only [mean2, avg, sum_add_distrib, add_div]

private lemma mean_mul (c : ℝ) (f : Cube ι → Cube κ → ℝ) :
    mean2 (fun x y => c * f x y) = c * mean2 f := by
  simp only [mean2, avg, ← mul_sum, mul_div_assoc]

private lemma mean_div (f : Cube ι → Cube κ → ℝ) (c : ℝ) :
    mean2 (fun x y => f x y / c) = mean2 f / c := by
  simp only [mean2, avg_div]

private lemma mean_const (c : ℝ) :
    mean2 (fun _ : Cube ι => fun _ : Cube κ => c) = c := by
  simp only [mean2, avg_const]

private lemma outside_bound {H : Cube ι → Prop} {w : Cube ι → Cube κ → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hout : ∀ x, ¬H x → avg (w x) ≤ c) :
    mean2 (fun x y => if H x then 0 else w x y) ≤ c := by
  unfold mean2
  apply le_trans _ (avg_const (ι := ι) c).le
  apply avg_mono
  intro x
  by_cases hh : H x
  · simpa only [if_pos hh, avg_const] using hc
  · simpa only [if_neg hh] using hout x hh

/-- Average the pointwise estimate, charging the residual against its second
moment and the uncovered rows against their conditional weights. -/
private theorem estimate (H : Cube ι → Prop) (P w R p q : Cube ι → Cube κ → ℝ)
    (B t δ : ℝ) (hB : 4 ≤ B) (ht : 1 ≤ t) (hd : 0 ≤ δ) (hd' : δ ≤ 1 / B^32)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ 1)
    (hhigh : 1 / B ≤ mean2 (fun x y => if t ≤ |P x y| then w x y else 0))
    (hout : ∀ x, ¬H x → avg (w x) ≤ 2 * (1 / B^32))
    (hr : mean2 (fun x y => (R x y)^2) ≤ B^6)
    (hq : ∀ x y, |q x y| ≤ B^28)
    (he : ∀ x, H x → ∀ y, P x y / t = R x y + p x y)
    (hclip : ∀ x y, (|p x y| ≤ B^24 → q x y = p x y) ∧
      (B^24 ≤ p x y → B^24 ≤ q x y) ∧ (p x y ≤ -(B^24) → q x y ≤ -(B^24))) :
    let b := mean2 (fun x y => sgn (P x y) * w x y * (R x y + q x y))
    0 < b ∧ δ^2 * mean2 (fun x y => (R x y + q x y)^2) ≤ b^2 := by
  intro b
  have hp : 0 < B := by linarith
  have hpt := mean_le (fun x y => pointwise hB ht (hw x y) (hq x y)
    (fun hx => he x hx y) (hclip x y))
  rw [mean_add, mean_add, mean_mul, mean_div] at hpt
  have hb : 1 / B^2 ≤ b := by
    refine correlation hB ((hhigh.trans hpt).trans ?_)
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (outside_bound (by positivity) hout) (by positivity)))
      (div_le_div_of_nonneg_right hr (by positivity))
  have hn := mean_le (fun x y => square_bound (R := R x y) (hq x y))
  rw [mean_add, mean_mul, mean_const] at hn
  refine conclude hB hb hd hd' (hn.trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num)) le_rfl).trans (norm_budget hB)

end Detector

theorem detect : Features → Truncate → Detect := by
  intro features truncate ι κ _ _ _ _ L s u a q S D t w hL hdim hq hw hstrat
  obtain ⟨θ, _, _, V, b, Z, R, hb, hz, hcount, hprod, hpolyZ, hpolyR, hr, he⟩ :=
    features ι κ L s u a q S D t hL hdim hq hstrat.toSelected hstrat.one hstrat.rows_small
  let B := room L s
  obtain ⟨hB, hhigh, hout, hlast⟩ := Detector.scales hL hstrat.range_s
  have hp : 0 < B := lt_of_lt_of_le (by norm_num) hB
  obtain ⟨U, hU, hclip⟩ := truncate θ V b (B^24) (by positivity) hb
  let p := fun x y => ∑ j, (Z x y j : ℝ) * V j
  let Q := fun x y => ∑ j, (Z x y j : ℝ) * U j
  have hpaired : paired Q := by
    have h := Joint.sum_poly (fun j x y => U j * (Z x y j : ℝ))
      (fun j => Joint.scalar (U j) (hpolyZ j))
    simpa only [Q, mul_comm (U _) _] using h
  refine ⟨fun x y => R x y + Q x y, Joint.plus hpolyR hpaired, ?_⟩
  exact Detector.estimate (hull S) (model u a q) w R p Q B t (err (level L (L+1)))
    hB hstrat.one (by unfold err; positivity) hlast hw (hhigh.trans hstrat.high)
    (fun x hx => (hstrat.outside x hx).trans (mul_le_mul_of_nonneg_left hout (by norm_num)))
    hr (fun x y => Detector.digital_bound hB hb hcount hprod hU _ (hz x y))
    he (fun x y => hclip _ (hz x y))

#print axioms detect

end
end Chow.Q
