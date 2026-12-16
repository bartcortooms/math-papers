import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! The finite extraction estimate of §4 of witness.md.
Fix the input, child, and Chebyshev index. H R z is the extracted
coefficient for the random set R and auxiliary signs z. -/
namespace Extraction
open Finset
noncomputable section

def mass (α : Type) [Fintype α] : ℝ := ∏ _i : α, (1/2 : ℝ)

def character {α : Type} (A : Finset α) (z : α → Bool) : ℝ :=
  ∏ i ∈ A, if z i then (1:ℝ) else -1

def coeff {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) (A : Finset α) : ℝ :=
  ∑ z, mass α * f z * character A z

/-- In the application μ is the law of a random set with inclusion
probability δ independently at each coordinate. Only the exact masses of
the events A ⊆ R for |A| = a are needed. The last premise is the result
of applying the Chebyshev coefficient functional to (6). -/
def Estimate : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (a : ℕ) (δ : ℝ)
    (μ : Finset α → ℝ) (H : Finset α → (α → Bool) → ℝ) (c : Finset α → ℝ),
    (∀ R, 0 ≤ μ R) →
    (∀ A : Finset α, A.card = a → (∑ R, if A ⊆ R then μ R else 0) = δ^a) →
    (∀ A : Finset α, A.card = a → ∀ R, ¬ A ⊆ R → coeff (H R) A = 0) →
    (∀ A : Finset α, A.card = a → (δ/2)^a * c A = ∑ R, μ R * coeff (H R) A) →
    δ^a * (∑ A : Finset α, if A.card = a then (c A)^2 else 0) ≤
      4^a * ∑ R, μ R * ∑ z, mass α * (H R z)^2

end
end Extraction
