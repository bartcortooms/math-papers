import ExpectedHierarchy

/-! Read with ExpectedHierarchy.lean. Extension of the degree two result
to every fixed higher degree. The additive shift depends on the degree. -/
namespace Hierarchy
noncomputable section

/-- Finite linear combinations of all squarefree monomials through degree d. -/
inductive AtMost {ι : Type} (d : ℕ) : (Cube ι → ℝ) → Prop
  | zero : AtMost d (fun _ => 0)
  | term (S : Finset ι) (hS : S.card ≤ d) : AtMost d (chi S)
  | add {p q} (hp : AtMost d p) (hq : AtMost d q) :
      AtMost d (fun x => p x + q x)
  | scale (a : ℝ) {p} (hp : AtMost d p) : AtMost d (fun x => a * p x)

/-- Index r means threshold degree r+1. Both constants are uniform in
dimension, the score, the competitor, and the error parameter L. -/
def UpperDegrees : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p g : Cube ι → ℝ),
      AtMost (r+1) p → (∀ x, |g x| ≤ 1) →
      let D := fun x => label p x - g x
      1 / (2:ℝ)^L ≤ avg (fun x => |D x|) →
      (1 / (2:ℝ)^(bits r (L+C)))^2 ≤ chowSq (r+1) D

end
end Hierarchy
