/- The local mathlib build lacks MeasureTheory.eLpNorm. We use its finite-sum
   formula with Real.rpow and uniform mass 1 / 2^n at each point. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log

/-- Heat smoothing on the uniform sign cube, with D acting by |S| on χ_S. -/
def StandardHeatBound : Prop :=
  ∀ (n d : ℕ) (p t : ℝ) (f : (Fin n → Bool) → ℝ), 2 ≤ p → 1 ≤ d → 0 ≤ t →
    let χ (S : Finset (Fin n)) (x : Fin n → Bool) := ∏ i ∈ S, if x i then (-1 : ℝ) else 1
    let fHat (S : Finset (Fin n)) := (∑ x, f x * χ S x) / (2 : ℝ)^n
    let heatAt (x : Fin n → Bool) :=
      ∑ S : Finset (Fin n), Real.exp (-t * S.card) * fHat S * χ S x
    let lp (g : (Fin n → Bool) → ℝ) :=
      Real.rpow ((∑ x, Real.rpow |g x| p) / (2 : ℝ)^n) (1 / p)
    (∀ S : Finset (Fin n), S.card < d → fHat S = 0) →
      lp heatAt ≤
        Real.exp (-((p - 1) / (256 * p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2) * lp f
