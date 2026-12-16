import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Common finite notation for the robust Chow inequality. -/
namespace Chow
noncomputable section
open Finset
open scoped BigOperators

abbrev Cube (ι : Type) := ι → Bool
def zi (b : Bool) : ℤ := if b then 1 else -1
def bit (b : Bool) : ℝ := (zi b : ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def avg (f : Cube ι → ℝ) : ℝ := (∑ x, f x) / (Fintype.card (Cube ι) : ℝ)
open Classical in
def prob (p : Cube ι → Prop) : ℝ := avg (fun x => if p x then 1 else 0)
def energy (a : ι → ℝ) : ℝ := ∑ i, (a i)^2
def lin (a : ι → ℝ) (x : Cube ι) : ℝ := ∑ i, a i * bit (x i)
def corr (f : Cube ι → ℝ) (i : ι) : ℝ := avg (fun x => f x * bit (x i))
def err (L : ℕ) : ℝ := 1 / (2:ℝ)^L
abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Row (d : ℕ) := Fin d → ℝ
variable {d : ℕ}
def view (B : Matrix ι (Fin d) ℤ) (x : Cube ι) : Vec d :=
  fun j => ∑ i, B i j * zi (x i)
def eval (y : Vec d) (v : Row d) : ℝ := ∑ j, (y j : ℝ) * v j
def liftW (B : Matrix ι (Fin d) ℤ) (v : Row d) : ι → ℝ :=
  fun i => ∑ j, (B i j : ℝ) * v j
def detR (H : Matrix (Fin d) (Fin d) ℤ) : ℝ := (H.det : ℝ)
def small (B : Matrix ι (Fin d) ℤ) (L : ℕ) : Prop :=
  (∀ i j, |B i j| ≤ 1) ∧ (∀ j, ∑ i, (B i j : ℝ)^2 ≤ (2:ℝ)^(20*L))
def basisRows (B : Matrix ι (Fin d) ℤ) : Prop :=
  ∀ j, ∃ i, ∀ k, B i k = if j = k then 1 else 0
def spans (S : Finset (Vec d)) : Prop :=
  ∀ v : Row d, (∀ y ∈ S, eval y v = 0) → v = 0
end
end Chow

