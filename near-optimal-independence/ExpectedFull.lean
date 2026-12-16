import ExpectedGain

/-! Explicit all-error bounds. The stated matching order is independent
of the number of input coordinates. With D = d+1, the depth, and h an
upper bound on the binary logarithm of the gate count M, the order is
O_D(h^d ((1+log h)^2 + l)). There is no upper limit on l. -/
namespace AC
noncomputable section
open Finset

def highWidth (D h l : ℕ) : ℕ :=
  8192 * (4^D * (128*D*l)) * (1024*(16*D*h))^(D-1)

def fullBudget (M d h l : ℕ) : ℕ :=
  if l ≤ h then sharpBudget d h l
  else if (M+1)^(d+1) ≤ l then 2*l
  else 2 * highWidth (d+1) h l

def AllErrors : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M d h l : ℕ},
    1 ≤ M → M ≤ 2^h → 1 ≤ d → 1 ≤ h → 1 ≤ l →
    ∀ P F : Func ι, (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 →
    UniformThrough P (fullBudget M d h l) → Circuit M (d+1) F →
      |(∑ x, P x * F x) - ∑ x, ((1/2:ℝ)^(Fintype.card ι)) * F x| ≤ (1/2:ℝ)^l

end
end AC
