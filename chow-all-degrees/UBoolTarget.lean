import ExpectedBoolean
import HierarchyTarget

/-! Conditional Boolean rounding with arbitrary fixed-order parity guards. -/
namespace Hierarchy
noncomputable section

/-- Enough randomness for dyadic rounding, hidden from all nonconstant
monomials through degree d. The mean is rounded *up* in each fiber. -/
def Coins : Prop :=
  ∀ d N : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (F : ℝ → Cube κ → ℝ), ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∀ y, F z y = 0 ∨ F z y = 2) ∧ z ≤ avg (F z) ∧ avg (F z) ≤ z + eps N / 2 ∧
      ∀ S : Finset κ, S.Nonempty → S.card ≤ d → moment (F z) S = 0

def BooleanConclude : Prop :=
  ∀ d L N : ℕ, Witness d L N → BooleanExample d L N

end
end Hierarchy


