import Final
import Pairing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Heat decay for real functions

Section 5 of *Almost linear heat smoothing on the Hamming cube for exponents at least two*.
We differentiate the absolute moment of `heat t f` term by term. The lower generator pairing
and the energy bound make the moment nonincreasing after multiplication by `exp (p λ t)`.
As specified in §8, `HeatBound` records the first inequality of (2) raised to the power `p`.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 5, integration step for Theorem 1, (2) (`heat`). A differentiable
function with nonpositive derivative on positive times is bounded by its initial value.
This will be applied to the moment multiplied by the integrating factor. -/
lemma anti_of_hasDeriv {F F' : ℝ → ℝ} (h : ∀ z, HasDerivAt F (F' z) z)
    (hneg : ∀ z, 0 < z → F' z ≤ 0) {z : ℝ} (hz : 0 ≤ z) : F z ≤ F 0 := by
  have hm : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := F') ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun z => (h z).continuousAt).continuousOn
    · exact fun z _ => (h z).hasDerivWithinAt
    · exact fun x hx => hneg x (by simpa using hx)
  exact hm Set.self_mem_Ici hz hz

/-- Section 1, multiplier definition before Theorem 1. Heat time `t` scales the
coefficient at `S` by `exp (-t * S.card)`, which preserves all missing levels. -/
lemma coeff_heat (t : ℝ) (f : Point n → ℝ) (S : Finset (Fin n)) :
    coeff (heat t f) S = Real.exp (-t * S.card) * coeff f S :=
  coeff_poly (fun S => Real.exp (-t * S.card) * coeff f S) S

/-- Section 5, auxiliary to (2). Fourier inversion at time zero supplies the initial
value for the differential inequality. -/
lemma heat_zero (f : Point n → ℝ) : heat 0 f = f := by
  funext x
  unfold heat
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact (inversion f x).symm

/-- Section 5, proof of Theorem 1, (2). Every heat iterate of a `d`-tail is again
a `d`-tail, so the energy estimate (3) applies along the entire flow. -/
lemma tail_heat {d : ℕ} {f : Point n → ℝ} (h : tail d f) (t : ℝ) : tail d (heat t f) :=
  fun S hS => by rw [coeff_heat, h S hS, mul_zero]

/-- Section 5, auxiliary to the differential inequality for (2). Differentiate
the finite Walsh expansion pointwise. Each term acquires the factor `-S.card`. -/
lemma hasDeriv_heat (f : Point n → ℝ) (x : Point n) (t : ℝ) :
    HasDerivAt (fun t => heat t f x)
      (∑ S : Finset (Fin n), Real.exp (-t * S.card) * (-1 * S.card) * coeff f S * walsh S x) t := by
  unfold heat
  apply HasDerivAt.fun_sum
  intro S _
  exact ((((hasDerivAt_neg' t).mul_const (S.card : ℝ)).exp).mul_const (coeff f S)).mul_const
    (walsh S x)

/-- Section 5, auxiliary to (1) and (2). Identify the real duality map
`v * |v| ^ (p - 2)` with the signed power `M_{p-1}(v)`, including at `v = 0`. -/
lemma mul_abs_rpow {p : ℝ} (hp : 2 ≤ p) (v : ℝ) : v * |v| ^ (p - 2) = signedPower (p - 1) v := by
  unfold signedPower
  have h := mul_rpow_sub_one (abs_nonneg v) (p := p - 1) (by linarith)
  rw [show p - 1 - 1 = p - 2 by ring] at h
  split_ifs with hv
  · rw [← h, abs_of_neg hv]
    ring
  · rw [← h, abs_of_nonneg (not_lt.mp hv)]

/-- Section 5, chain rule for the differential inequality leading to (2).
Writing the absolute power as a power of the square also handles zeros of `u`. -/
lemma hasDeriv_abs_rpow {p : ℝ} (hp : 2 ≤ p) {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun t => |u t| ^ p) (p * signedPower (p - 1) (u t) * u') t := by
  have squareForm : (fun t => |u t| ^ p) = fun t => (u t ^ 2) ^ (p / 2) := by
    funext t
    exact (sq_rpow_half (u t) p).symm
  rw [squareForm]
  have powerRule := (hu.fun_pow 2).rpow_const (p := p / 2) (Or.inr (by linarith))
  refine powerRule.congr_deriv ?_
  rw [← mul_abs_rpow hp, show p / 2 - 1 = (p - 2) / 2 by ring, sq_rpow_half,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring

/-- Section 5, differentiation step for Theorem 1, (2). Average the pointwise
chain rule over the cube to differentiate the `p`th moment of the heat flow. -/
lemma hasDeriv_moment {p : ℝ} (hp : 2 ≤ p) (f : Point n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => moment p (heat t f))
      (mean (fun x => p * signedPower (p - 1) (heat t f x) *
        (∑ S : Finset (Fin n), Real.exp (-t * S.card) * (-1 * S.card) * coeff f S * walsh S x)))
      t := by
  unfold moment mean
  exact (HasDerivAt.fun_sum (fun x _ => hasDeriv_abs_rpow hp (hasDeriv_heat f x t))).div_const _

/-- Section 5, derivative identity in the proof of (2). Rearrange the expression
in `hasDeriv_moment` as `-p` times the Fourier form of the generator pairing. -/
lemma deriv_value (p : ℝ) (f : Point n → ℝ) (t : ℝ) :
    mean (fun x => p * signedPower (p - 1) (heat t f x) *
        (∑ S : Finset (Fin n), Real.exp (-t * S.card) * (-1 * S.card) * coeff f S * walsh S x)) =
      -p * ∑ S : Finset (Fin n), (S.card : ℝ) *
        (coeff (heat t f) S * coeff (fun x => signedPower (p - 1) (heat t f x)) S) := by
  have distribute : ∀ x, p * signedPower (p - 1) (heat t f x) *
        (∑ S : Finset (Fin n), Real.exp (-t * S.card) * (-1 * S.card) * coeff f S * walsh S x) =
      ∑ S : Finset (Fin n), (-p * ((S.card : ℝ) * (Real.exp (-t * S.card) * coeff f S))) *
        (signedPower (p - 1) (heat t f x) * walsh S x) := by
    intro x
    rw [mul_sum]
    exact sum_congr rfl (by intros; ring)
  simp_rw [distribute, mean_sum, mean_mul_left, coeff_heat]
  rw [mul_sum]
  exact sum_congr rfl (fun S _ => by unfold coeff; ring)

/-- Section 5, Theorem 1, first inequality of (2) (`heat`) for real functions.
Combine (3) and (7) along the heat flow and integrate the resulting inequality for
the `p`th moment. The factor `p` in the exponent comes from taking the `p`th power. -/
theorem heatBound : HeatBound := by
  intro n d p t f hd hp ht htail
  have hp0 : 0 < p := by linarith
  have momentDerivative : ∀ s : ℝ, HasDerivAt (fun s => moment p (heat s f))
      (-p * ∑ S : Finset (Fin n), (S.card : ℝ) *
        (coeff (heat s f) S * coeff (fun x => signedPower (p - 1) (heat s f x)) S)) s :=
    fun s => (hasDeriv_moment hp f s).congr_deriv (deriv_value p f s)
  -- The factor p from differentiating the moment changes λ to p λ.
  have momentDecay : ∀ s : ℝ, -p * ∑ S : Finset (Fin n), (S.card : ℝ) *
        (coeff (heat s f) S * coeff (fun x => signedPower (p - 1) (heat s f x)) S) ≤
      -(4 * (p - 1) / p * rate d) * moment p (heat s f) := by
    intro s
    have pairing := pairing_lower hp (heat s f)
    have energyLower := energyBound n d p (heat s f) hd hp (tail_heat htail s)
    have hc0 : 0 ≤ 4 * (p - 1) / p ^ 2 := div_nonneg (by linarith) (by positivity)
    have pairingLower := (mul_le_mul_of_nonneg_left energyLower hc0).trans pairing
    have simplifyRate : p * (4 * (p - 1) / p ^ 2 * (rate d * moment p (heat s f))) =
        4 * (p - 1) / p * rate d * moment p (heat s f) := by
      field_simp
    have scaledPairing := mul_le_mul_of_nonneg_left pairingLower hp0.le
    rw [simplifyRate] at scaledPairing
    linarith
  -- The product rule produces two terms whose sum is nonpositive by momentDecay.
  have weightedDerivative : ∀ s : ℝ, HasDerivAt
      (fun s => Real.exp (s * (4 * (p - 1) / p * rate d)) * moment p (heat s f))
      (Real.exp (s * (4 * (p - 1) / p * rate d)) * (4 * (p - 1) / p * rate d) *
          moment p (heat s f) +
        Real.exp (s * (4 * (p - 1) / p * rate d)) *
          (-p * ∑ S : Finset (Fin n), (S.card : ℝ) *
            (coeff (heat s f) S * coeff (fun x => signedPower (p - 1) (heat s f x)) S))) s :=
    fun s => ((hasDerivAt_mul_const (4 * (p - 1) / p * rate d)).exp).fun_mul (momentDerivative s)
  have weightedBound := anti_of_hasDeriv weightedDerivative (fun s _ => by
    have weightedDecay := mul_le_mul_of_nonneg_left (momentDecay s)
      (Real.exp_pos (s * (4 * (p - 1) / p * rate d))).le
    linarith) ht
  simp only [zero_mul, Real.exp_zero, one_mul, heat_zero] at weightedBound
  -- Divide by the positive integrating factor to recover the decay estimate.
  have inverseWeight : Real.exp (-(4 * (p - 1) / p) * rate d * t) =
      (Real.exp (t * (4 * (p - 1) / p * rate d)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [inverseWeight, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  linarith

#print axioms heatBound

end
end HeatCube
