import ExpectedAck
import USeedTarget

/-! A sharper mass accounting for fixed-error and near-complement examples. -/
namespace Hierarchy
noncomputable section

def Strong (d : ℕ) (μ δ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p D R : Cube ι → ℝ),
    Homogeneous d p ∧ Aligned p D ∧ Residual d D R ∧
    μ ≤ avg (fun x => |D x|) ∧ ∀ x, |R x| ≤ δ

/-- With old representative bounded by δ and fresh mass at least a, the
active branch has weight c. Its correction costs at most 1-c. -/
def StrongComposition : Prop :=
  ∀ (d : ℕ) (μ δ a e c : ℝ), Strong (d+1) μ δ → Strong d a e →
    0 < a → 1/2 ≤ c → c ≤ 1 → δ ≤ (1-c)*a →
    Strong (d+1) (μ/2 + c*a/2) (c*e)

/-- The discrepancy after the final scaling can use the full range [−2,2]. -/
def Opposite (d : ℕ) (μ : ℝ) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p g : Cube ι → ℝ),
    Homogeneous d p ∧ (∀ x, |g x| = 1) ∧
    let D := fun x => label p x - g x
    2*μ ≤ avg (fun x => |D x|) ∧ chowSq d D ≤ (1/(2:ℝ)^N)^2

def StrongConclusion : Prop :=
  ∀ d μ N, Strong d μ (eps N / 4) → Opposite d μ N

end
end Hierarchy

