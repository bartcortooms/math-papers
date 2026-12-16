import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Standalone statement. The real parameter t is the square root of the
parity-bias budget. Each rule prescribes bit values on a named set. -/
namespace SmallBias
open Finset
noncomputable section

def Bias {n : ℕ} (P : (Fin n → Bool) → ℝ) (D : ℕ) (t : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2*D →
    |∑ x, P x * ∏ i ∈ S, (if x i then (1:ℝ) else -1)| ≤ t^2

def Err (w d : ℕ) (t : ℝ) : ℝ :=
  let D := 2*d+2*w
  2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w)) +
    ((2*w+1:ℕ):ℝ) * 2^(3*D) * t * (2 * (128*(w:ℝ))^D))

def WinnerBound : Prop :=
  ∀ (n m w d : ℕ) (vars : Fin m → Finset (Fin n)) (val : Fin m → Fin n → Bool)
    (P : (Fin n → Bool) → ℝ) (A : Finset (Fin m)) (t : ℝ),
    1 ≤ w → (400:ℝ)*w*(∑ i ∈ range (2*w), (1:ℝ)/((i:ℝ)+1))^2 ≤ d →
    (∀ j, (vars j).card ≤ w) → (∀ x : Fin n → Bool, ∃ j, ∀ i ∈ vars j, x i = val j i) →
    (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 → 0 ≤ t → t ≤ 1 → Bias P (2*d+2*w) t →
    let event := fun x : Fin n → Bool =>
      ∃ j ∈ A, (∀ i ∈ vars j, x i = val j i) ∧ ∀ l < j, ¬ (∀ i ∈ vars l, x i = val l i)
    |(∑ x, if event x then P x else 0) -
      ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ Err w d t

def ArbitraryDNF : Prop :=
  ∀ (n s w d : ℕ) (vars : Fin s → Finset (Fin n)) (val : Fin s → Fin n → Bool)
    (P : (Fin n → Bool) → ℝ) (t : ℝ),
    1 ≤ w → (400:ℝ)*w*(∑ i ∈ range (2*w), (1:ℝ)/((i:ℝ)+1))^2 ≤ d →
    (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 → 0 ≤ t → t ≤ 1 → Bias P (2*d+2*w) t →
    let event := fun x : Fin n → Bool => ∃ j, ∀ i ∈ vars j, x i = val j i
    |(∑ x, if event x then P x else 0) -
      ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ Err w d t + s * ((1/2:ℝ)^w + t^2)

end
end SmallBias
