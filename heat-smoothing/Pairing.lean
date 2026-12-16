import Lower
import Noise
import Project
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Ring.GeomSum

/-!
# From the two-point comparison to the generator

Section 5 of *Almost linear heat smoothing on the Hamming cube for exponents at least two*.
The paper sums (7) over edges. Here we average it with the noise kernel, divide by `1 - r`,
and take `r` to one from below. The resulting Fourier multiplier is the order of the character,
which gives the generator pairing needed for (1) (`pair`).
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 5, auxiliary to Theorem 1, (1). Average the lower comparison in (7)
with any valid constant `c` against `K r`. The sum measures the excess of the pairing
for `I - T_r` over `c` times its quadratic form on the signed half-power. -/
lemma noise_lower {p c : ℝ} (hc : ∀ a b : ℝ,
      c * (signedPower (p / 2) a - signedPower (p / 2) b) ^ 2 ≤
        (a - b) * (signedPower (p - 1) a - signedPower (p - 1) b))
    (f : Point n → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ ∑ S : Finset (Fin n), (1 - r ^ S.card) *
        (coeff f S * coeff (fun x => signedPower (p - 1) (f x)) S -
          c * (coeff (fun x => signedPower (p / 2) (f x)) S *
            coeff (fun x => signedPower (p / 2) (f x)) S)) := by
  -- Average the assumed comparison at the pair of values f x and f y.
  have averaged : mean (fun x => mean fun y => K r x y * (c *
        ((signedPower (p / 2) (f x) - signedPower (p / 2) (f y)) *
          (signedPower (p / 2) (f x) - signedPower (p / 2) (f y)))))
      ≤ mean (fun x => mean fun y => K r x y * ((f x - f y) *
        (signedPower (p - 1) (f x) - signedPower (p - 1) (f y)))) := by
    apply mean_le_mean
    intro x
    apply mean_le_mean
    intro y
    have h := hc (f x) (f y)
    rw [sq] at h
    exact mul_le_mul_of_nonneg_left h (K_nonneg hr0 hr1 x y)
  have factorConstant : ∀ x y, K r x y * (c *
        ((signedPower (p / 2) (f x) - signedPower (p / 2) (f y)) *
          (signedPower (p / 2) (f x) - signedPower (p / 2) (f y)))) =
      c * (K r x y *
        ((signedPower (p / 2) (f x) - signedPower (p / 2) (f y)) *
          (signedPower (p / 2) (f x) - signedPower (p / 2) (f y)))) := by
    intro x y
    exact mul_left_comm _ _ _
  simp_rw [factorConstant, mean_mul_left] at averaged
  -- Express both differences through the same spectral weights.
  have pairingForm := K_dirichlet r f (fun x => signedPower (p - 1) (f x))
  have energyForm := K_dirichlet r (fun x => signedPower (p / 2) (f x))
    (fun x => signedPower (p / 2) (f x))
  simp_rw [mul_sub]
  rw [sum_sub_distrib, pairingForm]
  have pullOutConstant : ∑ S : Finset (Fin n), (1 - r ^ S.card) *
        (c * (coeff (fun x => signedPower (p / 2) (f x)) S *
          coeff (fun x => signedPower (p / 2) (f x)) S)) =
      c * ∑ S : Finset (Fin n), (1 - r ^ S.card) *
        (coeff (fun x => signedPower (p / 2) (f x)) S *
          coeff (fun x => signedPower (p / 2) (f x)) S) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [pullOutConstant, energyForm]
  linarith

/-- Section 5, auxiliary to Theorem 1, (1). A nonnegative sum with weights
`1 - r ^ S.card` stays nonnegative after division by `1 - r` and passage to the
left limit at one. The new weights are `S.card`, including zero on the empty set. -/
lemma limit_one (a : Finset (Fin n) → ℝ)
    (h : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ ∑ S : Finset (Fin n), (1 - r ^ S.card) * a S) :
    0 ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * a S := by
  -- The geometric sum extends the divided expression continuously to r = 1.
  have dividedNonneg : ∀ r : ℝ, 0 ≤ r → r < 1 →
      0 ≤ ∑ S : Finset (Fin n), (∑ j ∈ range S.card, r ^ j) * a S := by
    intro r h0 h1
    have original := h r h0 h1.le
    have factorGap : ∑ S : Finset (Fin n), (1 - r ^ S.card) * a S =
        (1 - r) * ∑ S : Finset (Fin n), (∑ j ∈ range S.card, r ^ j) * a S := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      rw [← mul_neg_geom_sum]
      ring
    rw [factorGap] at original
    exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr h1)).mp original
  have continuousSum : Continuous fun r : ℝ => ∑ S : Finset (Fin n), (∑ j ∈ range S.card, r ^ j) * a S :=
    continuous_finset_sum _ fun S _ =>
      (continuous_finset_sum _ fun j _ => continuous_pow j).mul continuous_const
  have leftLimit : Filter.Tendsto (fun r : ℝ => ∑ S : Finset (Fin n), (∑ j ∈ range S.card, r ^ j) * a S)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ S : Finset (Fin n), (∑ j ∈ range S.card, (1 : ℝ) ^ j) * a S)) :=
    (continuousSum.tendsto 1).mono_left nhdsWithin_le_nhds
  have nonnegAtOne := ge_of_tendsto leftLimit (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact dividedNonneg r hr.1.le hr.2)
  simpa using nonnegAtOne

/-- Section 5, first display in the proof of Theorem 1, with a general constant `c`.
Taking the limit in `noise_lower` transfers the scalar comparison to the generator. -/
theorem pairing_lower_c {p c : ℝ} (hc : ∀ a b : ℝ,
      c * (signedPower (p / 2) a - signedPower (p / 2) b) ^ 2 ≤
        (a - b) * (signedPower (p - 1) a - signedPower (p - 1) b)) (f : Point n → ℝ) :
    c * energy (fun x => signedPower (p / 2) (f x)) ≤
      ∑ S : Finset (Fin n), (S.card : ℝ) *
        (coeff f S * coeff (fun x => signedPower (p - 1) (f x)) S) := by
  have excessNonneg := limit_one _ (fun r h0 h1 => noise_lower hc f h0 h1)
  simp_rw [mul_sub] at excessNonneg
  rw [sum_sub_distrib] at excessNonneg
  unfold energy
  rw [mul_sum]
  have energyTerm : ∀ S : Finset (Fin n), c *
      ((S.card : ℝ) * coeff (fun x => signedPower (p / 2) (f x)) S ^ 2) =
      (S.card : ℝ) * (c * (coeff (fun x => signedPower (p / 2) (f x)) S *
            coeff (fun x => signedPower (p / 2) (f x)) S)) := by
    intro S; ring
  simp_rw [energyTerm]
  linarith

/-- Section 5, first display in the proof of Theorem 1. Substitute the constant
`4 * (p - 1) / p ^ 2` from (7) (`twopoint`) to bound the generator pairing from below
by a multiple of the energy, before applying (3). -/
theorem pairing_lower {p : ℝ} (hp : 2 ≤ p) (f : Point n → ℝ) :
    4 * (p - 1) / p ^ 2 * energy (fun x => signedPower (p / 2) (f x)) ≤
      ∑ S : Finset (Fin n), (S.card : ℝ) *
        (coeff f S * coeff (fun x => signedPower (p - 1) (f x)) S) :=
  pairing_lower_c (twopoint_lower hp) f

end
end HeatCube
