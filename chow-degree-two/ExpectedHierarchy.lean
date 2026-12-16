import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Iterate

/-! Independent statements on the uniform sign cube.
Index r means degree r + 1. Expectations and signs are real-valued. -/
namespace Hierarchy
noncomputable section

abbrev Cube (ι : Type) := ι → Bool
variable {ι : Type}

def bit (a : Bool) : ℝ := if a then 1 else -1
def chi (S : Finset ι) (x : Cube ι) : ℝ := ∏ j ∈ S, bit (x j)

/-- Finite linear combinations of squarefree monomials of degree exactly d. -/
inductive Homogeneous (d : ℕ) : (Cube ι → ℝ) → Prop
  | zero : Homogeneous d (fun _ => 0)
  | term (S : Finset ι) (hS : S.card = d) : Homogeneous d (chi S)
  | add {p q} (hp : Homogeneous d p) (hq : Homogeneous d q) :
      Homogeneous d (fun x => p x + q x)
  | scale (a : ℝ) {p} (hp : Homogeneous d p) : Homogeneous d (fun x => a * p x)

variable [Fintype ι] [DecidableEq ι]
def avg (f : Cube ι → ℝ) := (∑ x, f x) / (Fintype.card (Cube ι) : ℝ)
def moment (f : Cube ι → ℝ) (S : Finset ι) := avg (fun x => f x * chi S x)
def chowSq (d : ℕ) (f : Cube ι → ℝ) :=
  ∑ S : Finset ι, if S.card ≤ d then (moment f S)^2 else 0
def label (p : Cube ι → ℝ) (x : Cube ι) : ℝ := if p x < 0 then -1 else 1

def start (r : ℕ) := 65536 + 3*r

/-- At each higher degree iterate the preceding precision bound. -/
def bits : ℕ → ℕ → ℕ
  | 0, L => L * (Nat.log 2 L - 10) / 2
  | r+1, L => (bits r)^[L - (start r + 1)] (start r)

def Example (d L N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p g : Cube ι → ℝ),
    Homogeneous d p ∧ (∀ x, |g x| ≤ 1) ∧
    let D := fun x => label p x - g x
    1/(2:ℝ)^L ≤ avg (fun x => |D x|) ∧
    (∀ S : Finset ι, S.card < d → moment D S = 0) ∧
    chowSq d D ≤ (1/(2:ℝ)^N)^2

def AllDegrees : Prop :=
  ∀ r L : ℕ, start r ≤ L → Example (r+1) L (bits r L)

def Quadratic : Prop :=
  ∀ L : ℕ, start 1 ≤ L → Example 2 L (bits 1 L)

/-- No fixed power of the logarithm suffices for quadratic thresholds. -/
def NoQuasipolynomial : Prop :=
  ∀ k L₀ : ℕ, ∃ L ≥ L₀, Example 2 L (L^k + 1)

end
end Hierarchy
