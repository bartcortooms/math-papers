import MathlibStatement
import Bridge
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory

/-- §5, Theorem 1, (2). Uniform integration is the normalized cube sum. -/
private theorem uniformIntegral {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∫ x, g x ∂(PMF.uniformOfFintype (Fin n → Bool)).toMeasure) =
      (∑ x, g x) / (2:ℝ)^n := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← div_eq_inv_mul, ← Finset.sum_div]
  rw [show (Fintype.card (Fin n → Bool) : ℝ) = 2^n by simp]

/-- §5, Theorem 1, (2). Identify the extended Lᵖ norm with the finite-sum p-th root. -/
private theorem uniformNorm {n : ℕ} {p : ℝ} (hp : 0 < p) (g : (Fin n → Bool) → ℝ) :
    eLpNorm g (ENNReal.ofReal p) (PMF.uniformOfFintype (Fin n → Bool)).toMeasure =
      ENNReal.ofReal (((∑ x, |g x| ^ p) / (2:ℝ)^n) ^ (1 / p)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, ← uniformIntegral (fun x => |g x| ^ p)]
  have hn : ∀ x, 0 ≤ |g x| ^ p := fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hn) (by positivity),
    ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (Filter.Eventually.of_forall hn)]
  simp only [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg
    (abs_nonneg _) hp.le]

/-- §5, Theorem 1, (2). The uniform probability version follows from the finite-sum estimate. -/
theorem mathlibHeatBound : MathlibHeatBound := by
  intro n d p t f hp hd ht μ χ fHat heatAt htail
  have hp0 : 0 < p := by linarith
  have hc : ∀ S, fHat S = (∑ x, f x * χ S x) / (2:ℝ)^n :=
    fun S => uniformIntegral (fun x => f x * χ S x)
  have h := standardHeatBound n d p t f hp hd ht (fun S hs => (hc S).symm.trans (htail S hs))
  unfold μ heatAt
  simp only [hc, uniformNorm hp0]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal h
