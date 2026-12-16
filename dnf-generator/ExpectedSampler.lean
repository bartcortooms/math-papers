import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Public specification of the binary-field sampler. Two independent
uniform field elements u,v produce the n signs ψ(v uⁱ), starting at i = 0.
Field construction and the choice of a nontrivial character are inputs.
-/

namespace Sampler

def FullBias : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (ψ : K → ℝ),
    (∀ x y, ψ (x + y) = ψ x * ψ y) → (∃ a, ψ a = -1) →
    (∀ x, ψ x = 1 ∨ ψ x = -1) ∧
      ∀ (n : ℕ) (S : Finset (Fin n)), S.Nonempty →
        |(∑ u : K, ∑ v : K, ∏ i ∈ S, ψ (v * u ^ i.val)) / (Fintype.card K : ℝ)^2|
          ≤ (n : ℝ) / Fintype.card K

end Sampler
