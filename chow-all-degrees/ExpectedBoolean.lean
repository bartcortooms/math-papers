import ExpectedHierarchy

/-! The second function returns a sign everywhere. It need not be a threshold.
On signs, average absolute error equals twice the disagreement probability. -/
namespace Hierarchy
noncomputable section

def BooleanExample (d L N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p g : Cube ι → ℝ),
    Homogeneous d p ∧ (∀ x, |g x| = 1) ∧
    let D := fun x => label p x - g x
    1/(2:ℝ)^L ≤ avg (fun x => |D x|) ∧ chowSq d D ≤ (1/(2:ℝ)^N)^2

def BooleanLower : Prop :=
  (∀ r L : ℕ, start r ≤ L → BooleanExample (r+1) L (bits r L)) ∧
  (∀ r j : ℕ, 1 ≤ r → BooleanExample (r+1) (65538+j) (bits r (start r+j))) ∧
  (∀ r j : ℕ, 28*65539 ≤ r+1 → BooleanExample (r+1) (3+j) (bits r (start r+j)))

end
end Hierarchy

