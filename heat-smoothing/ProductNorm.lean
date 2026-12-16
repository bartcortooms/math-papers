import ProductPair
import Hilbert

/-!
# Norm estimates for product observations

The last step of §5 of `heat.tex` deduces the generator bound in (2) from (1) by
Hölder's inequality. For the extension in `products.md`, §3, we use scaled Young
inequalities. They give the same conclusion without dividing by the input norm.
They also supply the lower and upper estimates for the heat curve in `ProductCurve`.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- Positivity needed to take real roots in the product version of §5, (2).
The averaged pth moment is in the domain on which the law is positive. -/
lemma ePos (hf : f ∈ A.P) : 0 ≤ eMoment A.law p f :=
  A.law.pos _ (dMom (M := model A) hf) fun a => moment_nonneg p (f a)

/-- Unnormalized product version of the identity preceding §4, (7). The pairing
with Φ(f) equals the pth moment, so the Young bound is exact when its inputs agree. -/
lemma normingEq (L : Law Ω) (hp : 2 ≤ p) (f : ArrayFn Ω n) :
    dot L f (norming p f) = eMoment L p f := by
  simp only [dot, norming, mul_signedPower (by linarith : p ≠ 0), eMoment, moment]

/-- Auxiliary inequality for the product proof of §5, (2). Apply Young's inequality
with conjugate exponents p and p/(p−1) to bound the pairing with Φ(g) by two moments. -/
lemma youngPair (hp : 2 ≤ p) (hf : f ∈ A.P) (hg : g ∈ A.P) :
    p * dot A.law f (norming p g) ≤ eMoment A.law p f + (p-1)*eMoment A.law p g := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have hq : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr rfl
  have hPointwise : ∀ a b : ℝ, p*(a*signedPower (p-1) b) ≤ |a|^p + (p-1)*|b|^p := by
    intro a b
    have hYoung := Real.young_inequality_of_nonneg (abs_nonneg a)
      (Real.rpow_nonneg (abs_nonneg b) (p-1)) hq
    rw [← Real.rpow_mul (abs_nonneg b), show (p-1)*(p/(p-1))=p by field_simp,
      ← abs_signedPower, ← abs_mul] at hYoung
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hYoung) hp0.le).trans_eq ?_
    field_simp
  -- Check the law's domain on both sides before averaging the pointwise inequality.
  have hAverage := avMono (dMul p (dMean (fun x => A.pq _ hf _ (normingMem hp hg) x x)))
    (dAdd (dMom (M := model A) hf) (dMul (p-1) (dMom (M := model A) hg))) (fun a => by
      unfold moment norming
      rw [← mean_mul_left, ← mean_mul_left, ← mean_add]
      exact mean_le_mean (fun x => hPointwise _ _))
  rwa [avMul, avAdd, avMul] at hAverage

/-- Two-sided form of `youngPair` for the product proof of §5, (2). Applying the
same estimate to −f controls the change of a pairing for either sign of a multiplier. -/
lemma absYoung (hp : 2 ≤ p) (hf : f ∈ A.P) (hg : g ∈ A.P) :
    |p * dot A.law f (norming p g)| ≤ eMoment A.law p f + (p-1)*eMoment A.law p g := by
  refine abs_le.mpr ⟨?_, youngPair hp hf hg⟩
  have hNeg := youngPair hp (A.P.smul_mem (-1:ℝ) hf) hg
  rw [dotScale] at hNeg
  have hEven : eMoment A.law p ((-1:ℝ) • f) = eMoment A.law p f := by
    simp [eMoment,moment]
  rw [hEven] at hNeg; linarith

/-- Product form of the implication from (1) to the generator bound in (2) of
`heat.tex`, §5. Test Young's inequality on g/c and f, then take pth roots. The
application to g = Df is in `productBound`. -/
lemma independentNorm (hp : 2 ≤ p) (hf : f ∈ A.P) (hg : g ∈ A.P) {c : ℝ} (hc : 0 < c)
    (hu : c * eMoment A.law p f ≤ dot A.law g (norming p f)) :
    c * eMoment A.law p f ^ (1 / p) ≤ eMoment A.law p g ^ (1/p) := by
  have hp0 : 0 < p := by linarith
  rw [norm_equiv_power hp0 hc.le (ePos hf) (ePos hg)]
  -- With g scaled by 1/c the assumed lower bound becomes the moment of f.
  have hYoung := youngPair hp (A.P.smul_mem c⁻¹ hg) hf
  have hScale : eMoment A.law p (c⁻¹ • g) = (c^p)⁻¹ * eMoment A.law p g := by
    simp only [eMoment, moment, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hc), Real.mul_rpow (inv_pos.mpr hc).le (abs_nonneg _),
      Real.inv_rpow hc.le, mean_mul_left, avMul]
  rw [hScale, dotScale] at hYoung
  have hLower : eMoment A.law p f ≤ c⁻¹ * dot A.law g (norming p f) := (le_inv_mul_iff₀ hc).mpr hu
  -- Cancel the common (p−1) times the moment of f in the two bounds.
  rw [← le_inv_mul_iff₀ (Real.rpow_pos_of_pos hc _)]
  linarith [mul_le_mul_of_nonneg_left hLower hp0.le]
end
end HeatCube.Replicas
