import ExpectedGenerator
import HeatFlow

/-!
# Pairing and generator bounds for real functions

Section 5 of *Almost linear heat smoothing on the Hamming cube for exponents at least two*.
Parseval takes the Fourier estimate `pairing_lower` back to the pairing in (1). Applying
Hölder to the same pairing gives the generator bound in (2), written in terms of moments
as in the statement audit in §8.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 1, definition preceding Theorem 1. The generator multiplies the Walsh
coefficient at `S` by its order. This identifies the multiplier in `pairing_lower`. -/
lemma coeff_generator (f : Point n → ℝ) (S : Finset (Fin n)) :
    coeff (generator f) S = (S.card : ℝ) * coeff f S :=
  coeff_poly (fun S => (S.card : ℝ) * coeff f S) S

/-- Section 5, constants in (1) (`pair`). Factor the rate into the lower comparison
constant from (7) and the energy coefficient `rate d` from (3). -/
lemma decay_eq (p : ℝ) (d : ℕ) : decay p d = 4 * (p - 1) / p ^ 2 * rate d := by
  unfold decay rate
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Section 5, Theorem 1, (1) (`pair`) for real functions. Combine the homogeneous
energy bound with the lower two-point comparison and use Parseval to return to the cube. -/
theorem pairingBound : PairingBound := by
  intro n d p f hd hp ht
  have hc : 0 ≤ 4 * (p - 1) / p ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [decay_eq, mul_assoc]
  have energyLower := energyBound n d p f hd hp ht
  have spectralLower := (mul_le_mul_of_nonneg_left energyLower hc).trans (pairing_lower hp f)
  refine spectralLower.trans_eq ?_
  have pairAsProduct : (fun x => |f x| ^ (p - 2) * f x * generator f x) =
      fun x => generator f x * signedPower (p - 1) (f x) := by
    funext x
    rw [← mul_abs_rpow hp]
    ring
  rw [pairAsProduct, parseval]
  simp_rw [coeff_generator, mul_assoc]

/-- Section 5, auxiliary to (2). Nonnegativity of the absolute moment permits the
split into zero and positive cases before dividing out the dual norm. -/
lemma moment_nonneg (p : ℝ) (f : Point n → ℝ) : 0 ≤ moment p f :=
  mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Section 5, Hölder step for the second inequality of (2) (`heat`). A lower bound
on the absolute pairing implies `c ‖f‖ₚ ≤ ‖g‖ₚ` after cancellation of `‖f‖ₚ ^ (p - 1)`
when the moment is positive. The zero case requires no cancellation. -/
lemma norm_from_pairing {p c : ℝ} (hp : 2 ≤ p) (f g : Point n → ℝ)
    (h : c * moment p f ≤ mean (fun x => |g x| * |f x| ^ (p - 1))) :
    c * moment p f ^ (1 / p) ≤ moment p g ^ (1 / p) := by
  let q := p / (p - 1)
  have hc : p.HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr rfl
  have hq : (p - 1) * q = p := hc.sub_one_mul_conj
  -- Hölder bounds the pairing by the product of the norm and the dual norm.
  have holderBound := h.trans (mean_holder (fun x => abs_nonneg (g x))
    (fun x => Real.rpow_nonneg (abs_nonneg (f x)) (p - 1)) hc)
  simp_rw [← Real.rpow_mul (abs_nonneg _), hq] at holderBound
  change c * moment p f ≤ moment p g ^ (1 / p) * moment p f ^ (1 / q) at holderBound
  rcases (moment_nonneg p f).eq_or_lt with hz | hpos
  · rw [← hz, Real.zero_rpow (by positivity : 1 / p ≠ 0), mul_zero]
    exact Real.rpow_nonneg (moment_nonneg p g) _
  -- Only the positive case reaches this cancellation.
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1 / q))
  rw [mul_assoc, ← Real.rpow_add hpos, show 1 / p + 1 / q = 1 by
    simpa [one_div] using hc.inv_add_inv_eq_one, Real.rpow_one]
  exact holderBound

/-- Section 5, Theorem 1, second inequality of (2) (`heat`) for real functions.
Take absolute values in (1) and apply `norm_from_pairing` with `g = Df`. -/
theorem generatorBound : GeneratorBound := by
  intro n d p f hd hp ht
  apply norm_from_pairing hp
  refine (pairingBound n d p f hd hp ht).trans (mean_le_mean fun x => ?_)
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one' (abs_nonneg _) (by linarith)]
  ring

#print axioms pairingBound
#print axioms generatorBound
end
end HeatCube
