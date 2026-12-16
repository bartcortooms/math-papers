import ExpectedAck

/-! A Boolean function that differs almost everywhere from a polynomial
threshold function, with arbitrarily small visible discrepancy.
All logarithms used for the error and precision parameters are binary. -/
namespace Hierarchy
noncomputable section

/-- At every integral L ≥ 0, including the separation 1 in mean absolute error. -/
def EndpointLower : Prop :=
  ∀ d L : ℕ, 28*65539 ≤ d → BooleanExample d L (ack (d+1) L)

/-- The target sign and the Boolean competitor disagree with probability
at least 1−2⁻ˢ and the Euclidean norm through degree d is at most 2⁻ᴺ. -/
def NearExample (d s N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p g : Cube ι → ℝ),
    Homogeneous d p ∧ (∀ x, |g x| = 1) ∧
    let D := fun x => label p x - g x
    2*(1 - 1/(2:ℝ)^s) ≤ avg (fun x => |D x|) ∧
    chowSq d D ≤ (1/(2:ℝ)^N)^2

/-- Each extra degree halves an upper bound on the agreement. -/
def NearAck : Prop :=
  ∀ b s : ℕ, 28*65539 ≤ b → 28*(s+3) ≤ b →
    NearExample (b+s) s (ack (b+1) 0)

/-- Exponentially little agreement defeats every primitive recursive
precision budget in the degree, for all sufficiently large degrees. -/
def NearPrimitive : Prop :=
  ∀ F : ℕ → ℕ, Primrec F → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    NearExample d (d/30) (F d + 1)

end
end Hierarchy

