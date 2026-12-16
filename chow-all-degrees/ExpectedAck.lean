import ExpectedDegrees
import ExpectedBoolean
import Mathlib.Computability.Ackermann

/-! Standard Ackermann function normalized as in mathlib.
ack 0 n = n+1, ack (m+1) 0 = ack m 1,
ack (m+1) (n+1) = ack m (ack (m+1) n).
The two arguments are degree plus one and a shift of the error exponent.
The parameter measures the log of the inverse Euclidean Chow tolerance. -/
namespace Hierarchy
noncomputable section

def AckUpperFrom (d₀ c : ℕ) : Prop :=
  ∀ d L : ℕ, d₀ ≤ d →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p g : Cube ι → ℝ),
      AtMost d p → (∀ x, |g x| ≤ 1) →
      let D := fun x => label p x - g x
      1 / (2:ℝ)^L ≤ avg (fun x => |D x|) →
      (1 / (2:ℝ)^(ack (d+1) (L+c)))^2 ≤ chowSq d D

def AckUpper : Prop :=
  AckUpperFrom 3 9 ∧ AckUpperFrom 4 8 ∧ AckUpperFrom 5 7

def AckLower : Prop :=
  (∀ d L : ℕ, 3 ≤ d → 65538 ≤ L → BooleanExample d L (ack (d+1) (L-65537))) ∧
  (∀ d L : ℕ, 28*65539 ≤ d → 3 ≤ L → BooleanExample d L (ack (d+1) (L-2)))

/-- For every primitive recursive bit budget in the degree, in all
sufficiently large degrees there are Boolean examples at error 1/8
with Euclidean Chow distance at most half the prescribed tolerance. -/
def NoPrimitiveBudget : Prop :=
  ∀ F : ℕ → ℕ, Primrec F → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    BooleanExample d 3 (F d + 1)

end
end Hierarchy

