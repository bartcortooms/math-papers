import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log

/-! Independent statements of (1) and the heat estimate in (2) in short.md.
These definitions are for statement audit. The proof in Thin.lean concerns
the auxiliary signed-measure estimate in Section 2 only. -/

namespace HeatCube
open Finset
noncomputable section

abbrev Point (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def mean (f : Point n → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Point n)

def walsh (S : Finset (Fin n)) (x : Point n) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

def coeff (f : Point n → ℝ) (S : Finset (Fin n)) : ℝ :=
  mean fun x => f x * walsh S x

def tail (d : ℕ) (f : Point n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → coeff f S = 0

def energy (h : Point n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * coeff h S ^ 2

def signedPower (a v : ℝ) : ℝ :=
  if v < 0 then -(|v| ^ a) else |v| ^ a

def moment (p : ℝ) (f : Point n → ℝ) : ℝ :=
  mean fun x => |f x| ^ p

def heat (t : ℝ) (f : Point n → ℝ) (x : Point n) : ℝ :=
  ∑ S : Finset (Fin n), Real.exp (-t * S.card) * coeff f S * walsh S x

def rate (d : ℕ) : ℝ :=
  (d : ℝ) / (1024 * ((Nat.log 2 d : ℝ) + 1)^2)

def EnergyBound : Prop :=
  ∀ (n d : ℕ) (p : ℝ) (f : Point n → ℝ), 1 ≤ d → 2 ≤ p → tail d f →
    rate d * moment p f ≤ energy (fun x => signedPower (p/2) (f x))

def HeatBound : Prop :=
  ∀ (n d : ℕ) (p t : ℝ) (f : Point n → ℝ), 1 ≤ d → 2 ≤ p → 0 ≤ t → tail d f →
    moment p (heat t f) ≤
      Real.exp (-(4 * (p-1) / p) * rate d * t) * moment p f

/-- The sign cube case of the time-dependent bound (1) in time.md,
again stated after raising both sides to the power p. -/
def SmallTimeBound : Prop :=
  ∀ (n d : ℕ) (p t : ℝ) (f : Point n → ℝ), 1 ≤ d → 2 ≤ p → 0 < t → tail d f →
    let m := min ((Nat.log 2 d : ℝ) + 1) (1 + max 0 (Real.log (1/t) / Real.log 2))
    moment p (heat t f) ≤
      Real.exp (-((p-1) * d * t / (65536 * p * m^2))) * moment p f

end
end HeatCube
