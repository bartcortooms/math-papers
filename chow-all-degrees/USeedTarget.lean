import ExpectedUniform
import HierarchyTarget
import HierarchyCube

namespace Hierarchy
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Lift : Prop :=
  ∀ d L N : ℕ, Witness d L N → Witness (d+1) L N

def Dense : Prop :=
  ∀ N : ℕ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → Witness d 1 N

/-- A score p, a Boolean label f, a positive scale u and a density h.
Weighting by any function of u multiplies the degree-d moments of the
label by the corresponding mean under density h. -/
structure Tilt (d : ℕ) (p f u h : Cube ι → ℝ) : Prop where
  poly : Homogeneous d p
  strict : ∀ x, 0 < p x * f x
  sign : ∀ x, |f x| = 1
  pos : ∀ x, 0 < u x
  nonneg : ∀ x, 0 ≤ h x
  lower : ∀ S : Finset ι, S.card < d → moment f S = 0
  identity : ∀ φ : ℝ → ℝ, ∀ S : Finset ι, S.card ≤ d →
    moment (fun x => f x * φ (u x)) S =
      moment f S * avg (fun x => h x * φ (u x))
  first : avg u ≤ (39/40:ℝ)^d
  second : avg (fun x => h x/u x) ≤ (39/40:ℝ)^d

def TiltBase : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p f u h : Cube ι → ℝ), Tilt 1 p f u h

def Tensor : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d e : ℕ) (p f u h : Cube ι → ℝ) (P F U H : Cube κ → ℝ),
    Tilt d p f u h → Tilt e P F U H →
    Tilt (d+e) (Switch.join p P) (Switch.join f F) (Switch.join u U) (Switch.join h H)

end
end Hierarchy
