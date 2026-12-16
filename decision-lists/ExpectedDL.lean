import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-! Public statements in terms of finite probabilities. These definitions
are checked separately and import only mathlib. A rule is a set of positions
and a prescription of one bit at each of those positions. -/
namespace DLCheck
open Finset
noncomputable section

def Matched {n : ℕ} (P : (Fin n → Bool) → ℝ) (p : Fin n → ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ k → ∀ v : Fin n → Bool,
    (∑ x, if ∀ i ∈ s, x i = v i then P x else 0) =
      ∏ i ∈ s, (if v i then p i else 1-p i)

/-- The list covers the whole cube, e.g. by an empty last rule. The event is
membership of the first matching index in an arbitrary set of indices. -/
def ListEstimate : Prop :=
  ∀ (n m w d : ℕ) (vars : Fin m → Finset (Fin n)) (val : Fin m → Fin n → Bool)
    (P : (Fin n → Bool) → ℝ) (p : Fin n → ℝ) (A : Finset (Fin m)),
    1 ≤ w →
    (400:ℝ)*w*(∑ i ∈ range (2*w), (1:ℝ)/((i:ℝ)+1))^2 ≤ d →
    (∀ j, (vars j).card ≤ w) →
    (∀ x : Fin n → Bool, ∃ j, ∀ i ∈ vars j, x i = val j i) →
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ x, 0 ≤ P x) →
    Matched P p (4*d+4*w) →
    let event := fun x : Fin n → Bool =>
      ∃ j ∈ A, (∀ i ∈ vars j, x i = val j i) ∧
        ∀ l < j, ¬ (∀ i ∈ vars l, x i = val l i)
    |(∑ x, if event x then P x else 0) -
      ∑ x, if event x then ∏ i, (if x i then p i else 1-p i) else 0| ≤
        2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w)))

/-- Explicit order for arbitrary-width DNFs, with no free parameter
depending on the input dimension. Nat.log is the floor logarithm. -/
def order (s : ℕ) : ℕ :=
  let w := Nat.log 2 s + 6
  let d := ⌈(400:ℝ)*w*(1+Real.log (2*(w:ℝ)))^2 + 65536*w⌉₊
  4*d + 4*w

def DNFEighth : Prop :=
  ∀ (n s : ℕ) (vars : Fin s → Finset (Fin n)) (val : Fin s → Fin n → Bool)
    (P : (Fin n → Bool) → ℝ),
    (∀ x, 0 ≤ P x) →
    (∀ t : Finset (Fin n), t.card ≤ order s → ∀ v : Fin n → Bool,
      (∑ x, if ∀ i ∈ t, x i = v i then P x else 0) = (1/2:ℝ)^t.card) →
    let event := fun x : Fin n → Bool => ∃ j, ∀ i ∈ vars j, x i = val j i
    |(∑ x, if event x then P x else 0) -
      ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ 1/8
end
end DLCheck
