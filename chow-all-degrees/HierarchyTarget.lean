import ExpectedHierarchy
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Hierarchy
noncomputable section

def eps (N : ℕ) : ℝ := 1 / (2:ℝ)^N

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Compatibility with the sign, required only at points that carry mass. -/
def Aligned (p D : Cube ι → ℝ) : Prop :=
  ∀ x, |D x| ≤ 1 ∧ (D x ≠ 0 → 0 < p x * D x)

/-- A uniformly small function with exactly the low-degree moments of D. -/
def Residual (d : ℕ) (D R : Cube ι → ℝ) : Prop :=
  (∀ S : Finset ι, S.card < d → moment D S = 0) ∧
  (∀ S : Finset ι, S.card ≤ d → moment D S = moment R S)

def Witness (d L N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p D R : Cube ι → ℝ),
    Homogeneous d p ∧ Aligned p D ∧ Residual d D R ∧
    eps L ≤ avg (fun x => |D x|) ∧ ∀ x, |R x| ≤ eps N / 2

def Linear : Prop := ∀ L, start 0 ≤ L → Witness 1 L (bits 0 L)

def Amplify : Prop :=
  ∀ d k N, Witness d k N → Witness (d+1) (k+2) N

def Compose : Prop :=
  ∀ d L k N, Witness (d+1) L k → Witness d k N → Witness (d+1) (L+1) N

def Conclude : Prop := ∀ d L N, Witness d L N → Example d L N

def Rate : Prop := ∀ k L₀ : ℕ, ∃ L ≥ L₀, start 1 ≤ L ∧ L^k + 1 ≤ bits 1 L

end
end Hierarchy
