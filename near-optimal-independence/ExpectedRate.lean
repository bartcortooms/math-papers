import ExpectedCircuit

/-! Natural parameters only. With d, l fixed, h logarithmic in M
gives order h^d (1+log h)^2 at depth d+1, error at most 2^(-l).
Natural logarithm conversions are unnecessary in the public statement. -/
namespace AC
noncomputable section
open Finset

def cut (d h : ℕ) : ℕ := 4 * (d+1) * h
def scale (d h : ℕ) : ℕ := 16 * (d+1) * h
def width (d h : ℕ) : ℕ :=
  2^21 * scale d h * (128 * (2048 * scale d h))^(d-1)
def cutoff (d h l : ℕ) : ℕ :=
  (2^64 * 2^l * (1 + Nat.log 2 (2 * width d h)))^2 * width d h
def budget (d h l : ℕ) : ℕ := 2 * (2 * cutoff d h l + width d h)

def BoundedIndependence : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M d h l : ℕ},
    1 ≤ M → M ≤ 2^h → 1 ≤ d → 1 ≤ l → l ≤ h →
    ∀ P F : Func ι, (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 →
    UniformThrough P (budget d h l) → Circuit M (d+1) F →
      |(∑ x, P x * F x) - ∑ x, ((1/2:ℝ)^(Fintype.card ι)) * F x| ≤ (1/2:ℝ)^l

end
end AC
