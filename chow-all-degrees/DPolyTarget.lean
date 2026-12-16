import DBase

namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def expansion (a : Finset ι → ℝ) (x : Cube ι) : ℝ := ∑ S, a S * chi S x

def moments (d : ℕ) (D : Cube ι → ℝ) :=
  ∑ S : Finset ι, if S.card ≤ d then (mom D S)^2 else 0

def Final : Prop :=
  (∀ r : ℕ, 2 ≤ r → ∃ C L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    AtMass (r+1) (L+3) (Hierarchy.bits r (L+C) / 2)) → Hierarchy.UpperDegrees

end
end Chow.Deg
