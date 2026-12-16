import QInterpolate
import ChowAnti

/-! A mean-square estimate for the terms left outside the integer forms. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Joint

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : ℕ} {S : Finset (Cube ι)} {D : Cube ι → ℕ}
    {a : κ → Option ι → ℝ} {t : ℝ} (E : ↥S → Entry ι κ)

theorem power_bound (h : ∀ i, Good L D a t i (E i)) (i : ↥S)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ vecSize (E i).A) {k : ℕ} (hk : k ≤ 2*D i) :
    z^k ≤ radius L (Fintype.card ι) (D i) ^ (2*D i) := by
  have hc := (h i).size
  exact (pow_le_pow_left₀ hz (hu.trans hc) k).trans
    (pow_le_pow_right₀ ((size_one _).trans hc) hk)

variable [DecidableEq ι] [DecidableEq κ]

private theorem mean_linear (r : κ → ℝ) (v : ℝ) :
    avg (fun y => (v * lin r y)^2) = |v|^2 * energy r := by
  have hn : (Fintype.card (Cube κ) : ℝ) ≠ 0 := by positivity
  simp only [avg, mul_pow, ← mul_sum, sq_abs]
  simp only [sq, AntiProof.second]
  field_simp

private theorem mean_sum {σ : Type} [Fintype σ] (f : σ → Cube κ → ℝ)
    (B : ℝ) (hb : ∀ i, avg (fun y => (f i y)^2) ≤ B) :
    avg (fun y => (∑ i, f i y)^2) ≤ (Fintype.card σ:ℝ)^2 * B := by
  have h (y : Cube κ) : (∑ i, f i y)^2 ≤ (Fintype.card σ : ℝ) * ∑ i, (f i y)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : σ => (1 : ℝ)) (fun i => f i y)
  calc
    _ ≤ avg (fun y => (Fintype.card σ:ℝ) * ∑ i, (f i y)^2) :=
      div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)
    _ = (Fintype.card σ:ℝ) * ∑ i, avg (fun y => (f i y)^2) := by
      simp only [avg, ← mul_sum, ← sum_div, mul_div_assoc]
      rw [sum_comm]
    _ ≤ (Fintype.card σ:ℝ) * ∑ _ : σ, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

private theorem mean_add (p r : Cube κ → ℝ) :
    avg (fun y => (p y + r y)^2) ≤
      2 * avg (fun y => (p y)^2) + 2 * avg (fun y => (r y)^2) := by
  simp only [avg, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun y _ => by
    nlinarith only [sq_nonneg (p y - r y)]) (by positivity)

theorem residual_bound (hD : ∀ i : ↥S, 1 ≤ D i) (h : ∀ i, Good L D a t i (E i)) (ht : 1 ≤ t)
    (q : Cube κ → ℝ) {B : ℝ} (hB : 4 ≤ B) (hS : (Fintype.card ↥S:ℝ) ≤ B)
    (hrow : ∀ i : ↥S, rowCost L (Fintype.card ι) (D i) ≤ B)
    (hq : avg (fun y => (q y)^2) ≤ B) :
    mean2 (fun x y => (residual E q t x y)^2) ≤ B^6 := by
  have hq' : avg (fun y => (q y / t)^2) ≤ B := by
    refine le_trans ?_ hq
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun y _ => ?_
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ ht)
  have he (x : Cube ι) (i : ↥S) : avg (fun y => (alpha E i x * lin (E i).r y)^2) ≤ B := by
    rw [mean_linear]
    have hd := hD i
    refine le_trans ?_ (hrow i)
    exact mul_le_mul (power_bound E h i (abs_nonneg _) (alpha_le E h i x) (by omega))
      (h i).remainder (sum_nonneg fun _ _ => sq_nonneg _) (by unfold radius; positivity)
  have hx (x : Cube ι) : avg (fun y => (residual E q t x y)^2) ≤ B^6 := by
    have hu := mean_sum (fun (i : ↥S) y => alpha E i x * lin (E i).r y) B (he x)
    refine le_trans (mean_add (fun y => q y / t)
      (fun y => ∑ i : ↥S, alpha E i x * lin (E i).r y)) ?_
    have h1 : 1 ≤ B := by linarith
    have h3 := hu.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hS 2) (by linarith : 0 ≤ B))
    have h4 : 4*B^3 ≤ B^4 := by
      rw [pow_succ, mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
    linarith only [hq', h3, h4, pow_le_pow_right₀ h1 (show 4 ≤ 6 by decide),
      le_self_pow₀ h1 (by decide : (3:ℕ) ≠ 0)]
  have hn : (Fintype.card (Cube ι):ℝ) ≠ 0 := by positivity
  have hfinal := div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun x _ => hx x))
    (show (0:ℝ) ≤ Fintype.card (Cube ι) by positivity)
  simpa only [mean2, avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn] using hfinal

end Joint
end
end Chow.Q
