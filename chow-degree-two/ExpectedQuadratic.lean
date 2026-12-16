import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log

/-! Quadratic Chow robustness on the uniform cube, independent of dimension.
The off-diagonal coefficient of a pair of different variables is A i j.
Logs in the precision formula are rounded down to whole numbers. -/
namespace ExpectedQuadratic
noncomputable section

def precision (L : ℕ) : ℕ :=
  2^(100000*L) * (2^60 * (L * (Nat.log 2 L + 1)))^(L+1)

def signBit (b : Bool) : ℝ := if b then 1 else -1
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mean (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (ι → Bool) : ℝ)

def threshold (c : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ) (x : ι → Bool) : ℝ :=
  if c + (∑ i, a i * signBit (x i)) +
      (∑ i, ∑ j, A i j * signBit (x i) * signBit (x j))/2 < 0 then -1 else 1

def chowSq (D : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, if S.card ≤ 2 then
    (mean (fun x => D x * ∏ i ∈ S, signBit (x i)))^2 else 0

def Robust : Prop :=
  ∀ (L : ℕ), 1000 ≤ L →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : ℝ) (a : ι → ℝ) (A : ι → ι → ℝ) (g : (ι → Bool) → ℝ),
    (∀ i, A i i = 0) → (∀ i j, A i j = A j i) → (∀ x, |g x| ≤ 1) →
    let D := fun x => threshold c a A x - g x
    32 / (2:ℝ)^L ≤ mean (fun x => |D x|) →
    (1 / (2:ℝ)^(precision L))^2 ≤ chowSq D

end
end ExpectedQuadratic
