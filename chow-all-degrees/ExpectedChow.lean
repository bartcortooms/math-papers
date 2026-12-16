import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! A stand-alone specification, with no imports from the proof.
The bits are independent uniform signs. Error is L1 distance, and the
test vector includes both the mean and every singleton coefficient. -/
namespace ExpectedChow
noncomputable section

def signBit (b : Bool) : ℝ := if b then 1 else -1

def mean {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (ι → Bool) : ℝ)

def Statement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ)
    (g : (ι → Bool) → ℝ) (L : ℕ), 1000 ≤ L → (∀ x, |g x| ≤ 1) →
    let f : (ι → Bool) → ℝ := fun x => if (∑ i, a i * signBit (x i)) < t then -1 else 1
    let D : (ι → Bool) → ℝ := fun x => f x - g x
    8 * (1 / (2:ℝ)^L) ≤ mean (fun x => |D x|) →
    1 ≤ (L:ℝ)^(300*L) * ((mean D)^2 + ∑ i, (mean (fun x => D x * signBit (x i)))^2)

end
end ExpectedChow
