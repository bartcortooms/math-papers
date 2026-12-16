import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! The complex cube with counting measure. Both sides of the norm inequality
    use the same moment, so the statement is unchanged by normalization. -/

namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate

abbrev Point (I : Type) := I → Bool

def change {I : Type} [DecidableEq I] (x : Point I) (i : I) : Point I :=
  fun j => if i = j then !(x j) else x j

def walsh {I : Type} (s : Finset I) (x : Point I) : ℂ :=
  ∏ i ∈ s, if x i then (-1 : ℂ) else 1

def lap {I : Type} [Fintype I] [DecidableEq I] (f : Point I → ℂ) (x : Point I) : ℂ :=
  ∑ i : I, (f x - f (change x i)) / 2

def low {I : Type} [Fintype I] [DecidableEq I] (d : ℕ) (f : Point I → ℂ) : Prop :=
  ∃ a : Finset I → ℂ, ∀ x, f x = ∑ s : Finset I with s.card ≤ d, a s * walsh s x

def moment {X : Type} [Fintype X] (p : ℕ) (f : X → ℂ) : ℝ :=
  ∑ x, ‖f x‖ ^ p

def pairing {X : Type} [Fintype X] (r : ℕ) (f g : X → ℂ) : ℂ :=
  ∑ x, conj (((‖f x‖ : ℝ) : ℂ) ^ (4*r) * f x) * g x

def polarPower {X : Type} (r : ℕ) (f : X → ℂ) (x : X) : ℂ :=
  (‖f x‖ : ℂ) ^ (2*r) * f x

def EnergyEstimate : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r d : ℕ) (f : Point I → ℂ),
    low d f → ‖pairing r f (lap f)‖ ≤
      4 * (2*(r : ℝ)+1) * d * moment (4*r+2) f

def Bernstein : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (r d : ℕ) (f : Point I → ℂ),
    low d f → moment (4*r+2) (lap f) ≤
      (16 * (2*(r : ℝ)+1) * d) ^ (4*r+2) * moment (4*r+2) f

end
end CubeBernstein
