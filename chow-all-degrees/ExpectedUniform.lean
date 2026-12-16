import ExpectedDegrees

/-! Uniformity in the degree and fixed-error lower bounds.
The conventions for labels, moments and precision are in ExpectedHierarchy. -/
namespace Hierarchy
noncomputable section

/-- A single explicit shift for all degrees at least three. -/
def UniformUpper : Prop :=
  ∀ r L : ℕ, 2 ≤ r →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p g : Cube ι → ℝ),
      AtMost (r+1) p → (∀ x, |g x| ≤ 1) →
      let D := fun x => label p x - g x
      1 / (2:ℝ)^L ≤ avg (fun x => |D x|) →
      (1 / (2:ℝ)^(bits r (start r + L + 5)))^2 ≤ chowSq (r+1) D

/-- Two uniform ranges. For large degrees the second line starts at
L = 3, corresponding to absolute error 1/8. -/
def UniformLower : Prop :=
  (∀ r j : ℕ, 1 ≤ r → Example (r+1) (65538+j) (bits r (start r+j))) ∧
  ∃ r₀ : ℕ, ∀ r j : ℕ, r₀ ≤ r → Example (r+1) (3+j) (bits r (start r+j))

/-- The diagonal at a single absolute error. -/
def FixedError : Prop :=
  ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Example (r+1) 3 (bits r (start r))

end
end Hierarchy
