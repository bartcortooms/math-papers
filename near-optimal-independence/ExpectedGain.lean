import ExpectedRate

/-! Error-dependent independence budget. The term linear in l supplements
a fixed cutoff determined by the width. -/
namespace AC
noncomputable section
open Finset

def sharpCutoff (d h l : ℕ) : ℕ :=
  (2^64 * (1 + Nat.log 2 (2 * width d h)))^2 * width d h + 2^33 * width d h * l

def sharpBudget (d h l : ℕ) : ℕ := 2 * (2 * sharpCutoff d h l + width d h)

def AccurateIndependence : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M d h l : ℕ},
    1 ≤ M → M ≤ 2^h → 1 ≤ d → 1 ≤ l → l ≤ h →
    ∀ P F : Func ι, (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 →
    UniformThrough P (sharpBudget d h l) → Circuit M (d+1) F →
      |(∑ x, P x * F x) - ∑ x, ((1/2:ℝ)^(Fintype.card ι)) * F x| ≤ (1/2:ℝ)^l

end
end AC
