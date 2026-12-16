import Generator

/-!
# Testing a normalized heat output

The time-dependent extension in `time.md`, §1, chooses its test function at the
output time. Here the input is `u` and the output is `c * v` with unit `p`-moment
for `v`. The projection argument of `heat.tex`, §4, recovers at least `3/4` of
the pairing with `v`. Multiplying by `c` keeps the error relative to the output.
The thinning estimate in §3, (6) (`decay`), then bounds `c`.
-/
namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Homogeneity in `heat.tex`, §5, proof of (1) (`pair`). Scaling by a positive constant
multiplies the moment by its `p`th power, as needed to normalize the output in
`time.md`, §1, (2). -/
lemma moment_scale {p c : ℝ} (hc : 0 < c) (f : Point n → ℝ) :
    moment p (fun x => c * f x) = c ^ p * moment p f := by
  unfold moment
  simp_rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [mean_mul_left]

/-- Energy counterpart of the homogeneity used in `heat.tex`, §5, proof of (1) (`pair`).
The energy in (3) (`energy`) and the moment scale by the same factor. -/
lemma energy_scale {p c : ℝ} (hc : 0 < c) (f : Point n → ℝ) :
    energy (fun x => signedPower (p/2) (c * f x)) =
      c ^ p * energy (fun x => signedPower (p/2) (f x)) := by
  simp_rw [signedPower_smul hc]
  unfold energy
  simp_rw [coeff_smul, mul_pow, rpow_half_sq hc.le]
  rw [mul_sum]
  exact sum_congr rfl (by intros; ring)

/-- The identity `T_{exp(-t)} = exp(-tD)` from `heat.tex`, §1, before Theorem 1.
It matches the noise parameter in §3, (6) (`decay`), to a heat time. -/
lemma noise_of_heat (t : ℝ) (f : Point n → ℝ) : noise (Real.exp (-t)) f = heat t f := by
  funext x
  unfold noise K heat
  simp_rw [sum_mul]
  rw [mean_sum]
  apply sum_congr rfl
  intro S _
  rw [mul_comm (-t), Real.exp_nat_mul]
  have e : ∀ y, Real.exp (-t) ^ S.card * (walsh S x * walsh S y) * f y =
      (Real.exp (-t) ^ S.card * walsh S x) * (f y * walsh S y) := by
    intro y; ring
  simp_rw [e, mean_mul_left]
  unfold coeff
  ring

/-- Semigroup step for `time.md`, §1, between (4) and the projection argument.
The Fourier multipliers of `heat.tex`, §1, Theorem 1, (2) (`heat`), compose
through a scalar rescaling of the input at time `s - τ`. -/
lemma heat_shift (τ s c : ℝ) (f : Point n → ℝ) :
    heat τ (fun x => c * heat (s-τ) f x) = fun x => c * heat s f x := by
  funext x
  conv_lhs => unfold heat
  conv_rhs => unfold heat
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  rw [coeff_smul, coeff_poly, show -s * (S.card : ℝ) =
    -τ * S.card + -(s-τ) * S.card by ring, Real.exp_add]
  ring

/-- The projection step of `heat.tex`, §4, proof of (3) (`energy`), used at the
normalized output in `time.md`, §1. The squared error threshold `1/256` costs
at most `1/4` in the pairing with `v`, even when `v` has no tail assumption. -/
private lemma normalized_output_pairing {p : ℝ} (hp : 2 ≤ p) (k : ℕ) (v : Point n → ℝ)
    (hv : moment p v = 1)
    (hE : energy (fun x => signedPower (p/2) (v x)) / (k+1 : ℝ) ≤ 1/256) :
    3/4 ≤ mean (fun x => v x * signedPower (2 - 2/p)
      (low k (fun y => signedPower (p/2) (v y)) x)) := by
  have hp0 : p ≠ 0 := by linarith
  let H := fun x => signedPower (p/2) (v x)
  let g := low k H
  let a := fun x => signedPower (2 - 2/p) (g x)
  have hH : mean (fun x => H x ^ 2) = 1 := by
    unfold H
    simp_rw [signedPower_sq]
    exact hv
  have hg : mean (fun x => g x ^ 2) ≤ 1 := (low_sq k H).trans hH.le
  have projectionError := proj_bound hp rfl (show (0:ℝ) ≤ 1 by norm_num) le_rfl v H g hv.le hH.le hg
    ((low_dist k H).trans hE)
  have noiseIdentity : noise 1 v = v := by
    simpa [heat_zero] using noise_of_heat 0 v
  have normingPower : ∀ x, signedPower (2-2/p) (H x) = signedPower (p-1) (v x) := by
    intro x
    unfold H
    rw [signedPower_signedPower]
    congr 1
    field_simp
  rw [noiseIdentity] at projectionError
  simp_rw [normingPower, mul_sub, mean_sub, mul_signedPower hp0] at projectionError
  change moment p v - mean (fun x => v x * a x) ≤ 1/4 at projectionError
  rw [hv] at projectionError
  change 3/4 ≤ mean (fun x => v x * a x)
  linarith

/-- Finite output test for the cube form of `time.md`, §1, (4).
Apply `heat.tex`, §3, (6) (`decay`), to the input `u`. At the other end of the
same pairing the low-degree test captures at least `3c/4` of the output. -/
lemma output_test {p : ℝ} (hp : 2 ≤ p) (d k J : ℕ) (u v : Point n → ℝ)
    (ht : tail d u) (hu : moment p u ≤ 1) (hv : moment p v = 1)
    {c : ℝ} (hc : 0 < c) (he : noise (1 - (1/2 : ℝ)^J) u = fun x => c * v x)
    (hE : energy (fun x => signedPower (p/2) (v x)) / (k+1 : ℝ) ≤ 1/256) :
    3/4 * c ≤ Real.exp ((2 * (k : ℝ) * ((J : ℝ) + 1) - d / ((J : ℝ) + 1)) / 2 ^ J) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr rfl
  have hsq : (2 - 2 / p) * (p / (p - 1)) = 2 := by field_simp
  let H := fun x => signedPower (p/2) (v x)
  let g := low k H
  let a := fun x => signedPower (2 - 2/p) (g x)
  have hH : mean (fun x => H x ^ 2) = 1 := by
    unfold H
    simp_rw [signedPower_sq]
    exact hv
  have hg : mean (fun x => g x ^ 2) ≤ 1 := (low_sq k H).trans hH.le
  have hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0 := by
    intro S h
    unfold g
    rw [coeff_low, if_neg (not_le.mpr h)]
  have captured : 3/4 ≤ mean (fun x => v x * a x) :=
    normalized_output_pairing hp k v hv hE
  have thinning := thin_apply hp hpq hsq d k J u g hu hg hk ht
  have outputLower : 3/4*c ≤ mean (fun x => noise (1-(1/2:ℝ)^J) u x * a x) := by
    rw [he]
    simp_rw [mul_assoc, mean_mul_left]
    rw [mul_comm (3/4:ℝ)]
    exact mul_le_mul_of_nonneg_left captured hc.le
  rw [noise_pair] at outputLower
  refine outputLower.trans (le_trans (le_of_eq ?_) ((le_abs_self _).trans thinning))
  exact sum_congr rfl fun S _ => by unfold a; ring

end
end HeatCube
