import ReplicaMean

/-!
# Comparing a power test to the norming function on selectors

For the product argument of `products.md` §3, we need the lower bound from
`heat.tex` §4 before taking the sample average. The two-point comparison
(7) (`twopoint`) controls the change under resampling. A scaled Young
inequality bounds the cost of replacing the signed power `H` by `g`
in terms of their squared distance. This keeps the moment visible
even when the selector function on one sample array has arbitrary norm.

We first resample all signs, then only a fixed set, and finally identify
the average over sets of marked blocks by the generating identity (5) (`gen`).
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Product auxiliary for §4, proof of (3) (`energy`). The signed-power
Lipschitz bound and Young's inequality replace the Hölder estimate there.
They charge the error in the pairing to a fraction of the moment, a fraction
of the squared norms and `128 * (b - c)^2`. -/
lemma scaleGap (hp : 2 ≤ p) (a b c : ℝ) :
    a * (signedPower (2-2/p) b - signedPower (2-2/p) c) ≤
      (1/32)*|a|^p + (1/64)*(b^2+c^2) + 128*(b-c)^2 := by
  have hp0 : 0 < p := by linarith
  have hExponentLo : 1 ≤ 2-2/p := by linarith [(div_le_one hp0).mpr hp]
  have hExponentHi : 2-2/p ≤ 2 := by linarith [show 0 < 2/p by positivity]
  -- Scale the distance by four before applying the three-factor inequality.
  have hYoung := mix3 hp rfl (abs_nonneg a) (show 0 ≤ 4 * |b-c| by positivity)
    (add_nonneg (abs_nonneg b) (abs_nonneg c))
  have hPowerDiff := mul_le_mul_of_nonneg_left
    (signedPower_lip hExponentLo hExponentHi b c) (abs_nonneg a)
  rw [← abs_mul] at hPowerDiff
  -- Bound the two variable weights uniformly for all p ≥ 2.
  have hMomentWeight := mul_le_mul_of_nonneg_right
    (show 1/p ≤ 1/2 by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith)
    (Real.rpow_nonneg (abs_nonneg a) p)
  have hSquareWeight := mul_le_mul_of_nonneg_right (show (2-2/p-1)/2 ≤ 1/2 by linarith)
    (sq_nonneg ((|b|+|c|)/2))
  have hMeanSquare : ((|b|+|c|)/2)^2 ≤ (b^2+c^2)/2 := by
    nlinarith [sq_abs b, sq_abs c, sq_nonneg (|b|-|c|)]
  linarith only [hYoung, (le_abs_self _).trans hPowerDiff, hMomentWeight,
    hSquareWeight, hMeanSquare, sq_abs (b-c)]

/-- Product auxiliary for §4 (7)–(8) (`twopoint`, `near`).
Average the two-point bound over independent selectors, then replace
the norming function by the signed power of `g`. The two moment costs
`1/32` and `1/64` leave `61/64` of the original moment. -/
lemma oneGap (hp : 2 ≤ p) (f g : Point n → ℝ) :
    let H := fun x => signedPower (p/2) (f x)
    let h := fun x => signedPower (2-2/p) (g x)
    (61/64)*moment p f ≤ mean f * mean h +
      2*(moment p f - mean H * mean H) + (1/64)*mean (fun x => g x ^ 2) +
      128*mean (fun x => (H x - g x)^2) := by
  intro H h
  let j := fun x => signedPower (p-1) (f x)
  have hp0 : p ≠ 0 := by linarith
  -- Expand both differences. Independence turns cross terms into products of means.
  have hResample := mean_le_mean (fun x => mean_le_mean (fun y => twopoint_upper hp (f x) (f y)))
  change mean (fun x => mean (fun y => (f x - f y)*(j x - j y))) ≤
    mean (fun x => mean (fun y => 2 * (H x-H y)^2)) at hResample
  have squareSub : ∀ a b : ℝ, (a-b)^2 = a^2 - 2*a*b + b^2 := by intros; ring
  have hNorming : ∀ x, f x*j x = |f x|^p := fun x => mul_signedPower hp0 (f x)
  have hHalfPower : ∀ x, H x^2 = |f x|^p := fun x => signedPower_sq p (f x)
  simp only [squareSub, sub_mul, mul_sub, hNorming, hHalfPower, mean_add, mean_sub, mean_const,
    mean_mul_left, mean_mul_right] at hResample
  -- Compare j with h at the second selector, keeping f at the first one.
  have hReplace := mean_le_mean (fun x => mean_le_mean (fun y => scaleGap hp (f x) (H y) (g y)))
  have hCompose : ∀ y, signedPower (2-2/p) (H y) = j y := by
    intro y; unfold H j; rw [signedPower_signedPower, show p/2*(2-2/p)=p-1 by field_simp]
  simp only [hCompose, hHalfPower, mean_add, mean_sub, mean_const,
    mean_mul_left, mean_mul_right] at hReplace
  unfold moment
  unfold h
  linarith

/-- Restriction from §2, Lemma 2 (`erasure`). Keep the signs outside
`T` fixed at `x` and take the signs in `T` from the variable `y`. -/
def restr (T : Finset (Fin n)) (f : Point n → ℝ) (x : Point n) := fun y => f (mix T x y)

/-- Auxiliary for §4 (8) (`near`). Pair two observations that share
the signs outside `T` and use independent signs inside `T`. -/
def restPair (T : Finset (Fin n)) (f h : Point n → ℝ) :=
  mean (fun x => mean (restr T f x) * mean (restr T h x))

/-- Product auxiliary for §4 (8) (`near`). Apply `oneGap` on each
restriction and average the frozen signs. Only the two pairings depend on `T`. -/
lemma restGap (hp : 2 ≤ p) (f g : Point n → ℝ) (T : Finset (Fin n)) :
    let H := fun x => signedPower (p/2) (f x)
    let h := fun x => signedPower (2-2/p) (g x)
    (61/64)*moment p f ≤ restPair T f h +
      2*(moment p f - restPair T H H) + (1/64)*mean (fun x => g x ^ 2) +
      128*mean (fun x => (H x - g x)^2) := by
  intro H h
  have hOnRestrictions := mean_le_mean (fun x => oneGap hp (restr T f x) (restr T g x))
  simp only [moment, restr, mean_add, mean_sub, mean_mul_left] at hOnRestrictions
  rw [mean_mix T (fun x => |f x|^p), mean_mix T (fun x => g x^2),
    mean_mix T (fun x => (signedPower (p/2) (f x) - g x)^2)] at hOnRestrictions
  exact hOnRestrictions

/-- Block version of §2 (5) (`gen`) at zero. A Walsh monomial survives
exactly when no marked block meets its support. The exponent of `1 - δ`
therefore counts distinct blocks in the image of the support. -/
lemma restId (B : Fin n → Fin m) (δ : ℝ) (f h : Point n → ℝ) :
    ∑ T, wδ δ T * restPair (markSet B T) f h =
      ∑ S, coeff f S * coeff h S * (1-δ)^(S.image B).card := by
  have hSurvival : ∀ T, restPair (markSet B T) f h =
      ∑ S, (coeff f S * coeff h S) * (0:ℝ)^(S.image B ∩ T).card := by
    intro T
    -- The constant coefficient on the restricted cube is its conditional mean.
    have hEmptyCoeff := rc_pair (markSet B T) f h ∅
    simp only [rc, coeff_empty] at hEmptyCoeff
    refine hEmptyCoeff.trans (sum_congr rfl fun S _ => ?_)
    rw [← mark_image]
    by_cases hDisjoint : S ∩ markSet B T = ∅
    · simp [hDisjoint]
    · have hImage : (S ∩ markSet B T).image B ≠ ∅ := by simpa
      simp [hDisjoint, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hImage))]
  -- Average the survival indicator separately for each support S.
  simp_rw [hSurvival, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp_rw [mul_left_comm (wδ δ _) (coeff f S * coeff h S)]
  rw [← mul_sum, sum_w_pow]
  simp
end
end HeatCube.Replicas
