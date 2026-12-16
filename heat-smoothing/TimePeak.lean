import TimeParams

/-!
# Energy at a maximum of a weighted moment

Write `M(s)` for the output moment and `G(s) = exp(sα) M(s)`. At a maximum
of `G` after the midpoint, we can compare `G(s)` with `G(s - τ)`. This forces
a lower bound on energy via the test in `TimeTest`. The left derivative at
the same point gives an upper bound via `heat.tex`, §5. These two comparisons
replace the tensor limit and averaging in `time.md`, §§1–2.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Auxiliary comparison for the finite version of `time.md`, §1, (3).
If `x` and `y` are the moments at times `s-τ` and `s`, rescaling the earlier
function by `exp(-ατ)` makes its moment at most `y`. This is the normalization
needed to apply `heat.tex`, §3, (6) (`decay`). -/
private lemma weighted_step_moment {p α τ s x y : ℝ} (hp : 2 ≤ p) (hα0 : 0 ≤ α)
    (hτ0 : 0 ≤ τ) (hx : 0 ≤ x)
    (hmax : Real.exp ((s-τ)*α) * x ≤ Real.exp (s*α) * y) :
    Real.exp (-(α*τ)) ^ p * x ≤ y := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s*α))
  rw [← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hx) hmax
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ p by linarith) (mul_nonneg hα0 hτ0)]

/-- Finite substitute for the lower bound (3) in `time.md`, §1. A weighted
moment at least as large as one step earlier forces the energy threshold of
`heat.tex`, §4, proof of (3) (`energy`), at the current output. -/
lemma peakEnergy {p τ s α : ℝ} (hp : 2 ≤ p) {d J : ℕ} (f : Point n → ℝ)
    (ht : tail d f) (hα0 : 0 ≤ α) (hα : α ≤ localEnergy d J)
    (hd : 4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2/(2:ℝ)^J) (he : Real.exp (-τ) = 1 - (1/2:ℝ)^J)
    (hpos : 0 < moment p (heat s f))
    (hmax : Real.exp ((s-τ)*α) * moment p (heat (s-τ) f) ≤
      Real.exp (s*α) * moment p (heat s f)) :
    localEnergy d J * moment p (heat s f) ≤
      energy (fun x => signedPower (p/2) (heat s f x)) := by
  obtain ⟨k,hk,hcut⟩ := timeCut d J hτ0 hτ hα hd
  let c := moment p (heat s f) ^ (-(1/p))
  let a := Real.exp (-(α*τ))
  have ha : 0 < a := Real.exp_pos _
  have hc : 0 < c := Real.rpow_pos_of_pos hpos _
  have hp0 : 0 < p := by linarith
  have hc1 : c ^ p * moment p (heat s f) = 1 := by
    unfold c
    rw [← Real.rpow_mul hpos.le, show -(1/p)*p = -1 by field_simp, Real.rpow_neg_one,
      inv_mul_cancel₀ hpos.ne']
  have hv : moment p (fun x => c * heat s f x) = 1 := (moment_scale hc _).trans hc1
  -- The factor a compensates for the possible growth of the earlier moment.
  have inputComparison : a ^ p * moment p (heat (s-τ) f) ≤ moment p (heat s f) :=
    weighted_step_moment (s := s) hp hα0 hτ0 (moment_nonneg _ _) hmax
  have hu : moment p (fun x => (a*c)*heat (s-τ) f x) ≤ 1 := by
    rw [moment_scale (mul_pos ha hc), Real.mul_rpow ha.le hc.le, mul_comm (a^p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left inputComparison (by positivity : 0 ≤ c^p)).trans_eq hc1
  have htu : tail d (fun x => (a*c)*heat (s-τ) f x) := by
    intro S h
    rw [coeff_smul,tail_heat ht _ S h, mul_zero]
  have hnoise : noise (1-(1/2:ℝ)^J) (fun x => (a*c)*heat (s-τ) f x) =
      fun x => a * (c * heat s f x) := by
    rw [← he, noise_of_heat, heat_shift]
    simp_rw [mul_assoc]
  -- Low energy would make the output test capture more than thinning allows.
  by_contra! hbad
  have normalizedEnergy := mul_le_mul_of_nonneg_left hbad.le (by positivity : 0 ≤ c^p)
  rw [mul_left_comm, hc1, mul_one, ← energy_scale hc] at normalizedEnergy
  have tested := output_test hp d k J _ _ htu hu hv ha hnoise
    ((div_le_div_of_nonneg_right normalizedEnergy (by positivity)).trans hk)
  have comparison := tested.trans (Real.exp_le_exp.mpr hcut)
  rw [sub_eq_add_neg, Real.exp_add] at comparison
  have expBound := mul_le_mul_of_nonneg_right exp_neg_half ha.le
  change 3/4 * a ≤ Real.exp (-(1/2)) * a at comparison
  linarith

/-- Calculus auxiliary for `time.md`, §2, replacing integration of (2).
A maximum at positive time has nonnegative left derivative, even at the
right endpoint. This permits the differentiation step of `heat.tex`, §5,
proof of (2) (`heat`), at the maximizing time. -/
lemma leftPeak {t s v : ℝ} {F : ℝ → ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h : HasDerivAt F v s) (hmax : IsMaxOn F (Set.Icc 0 t) s) : 0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax (show x ∈ Set.Icc 0 t from
    ⟨hx.1.le, hx.2.le.trans hst⟩))) (sub_nonpos.mpr hx.2.le)

/-- Contractivity from `heat.tex`, §4, proof of (3) (`energy`), for the
heat parametrization. The early maximum argument for `time.md`, §2, (1),
only needs the bound by the initial moment. -/
lemma heatContract {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) (f : Point n → ℝ) :
    moment p (heat t f) ≤ moment p f := by
  rw [← noise_of_heat]
  exact noise_contract (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by linarith) f

/-- Upper bound on energy at a late maximum. The derivative estimate in
`time.md`, §1, (2), follows from `heat.tex`, §4, (7) (`twopoint`), and the
differentiation in §5. The weight contributes `α` times the current moment. -/
lemma timePeak {s t p α : ℝ} (hp : 2 ≤ p) (ht : 0 < t) (f : Point n → ℝ)
    (hs : t/2 < s) (hst : s ≤ t)
    (hmax : IsMaxOn (fun z => Real.exp (z*α) * moment p (heat z f)) (Set.Icc 0 t) s) :
    p * (4*(p-1)/p^2) * energy (fun x => signedPower (p/2) (heat s f x)) ≤
      α * moment p (heat s f) := by
  have hφ := (hasDeriv_moment hp f s).congr_deriv (deriv_value p f s)
  have h := leftPeak (by linarith : 0 < s) hst
    (((hasDerivAt_mul_const α).exp).fun_mul hφ) hmax
  have hh := mul_le_mul_of_nonneg_left (pairing_lower hp (heat s f)) (by linarith : 0 ≤ p)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s*α))
  have h' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (s*α)).le
  linarith

end
end HeatCube
