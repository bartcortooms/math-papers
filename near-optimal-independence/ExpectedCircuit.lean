import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log

/-! A circuit is unrolled one gate at a time. A gate has any number
of literal inputs and up to M gate inputs of lower depth. Every input
edge and the output can be negated. This class includes shared circuits
with at most M gates by removing duplicate inputs and propagating
contradictory inputs at each gate. The expansion allows different
subcircuits at different occurrences of a gate. -/
namespace AC
noncomputable section
open Finset
abbrev Cube (ι : Type) := ι → Bool
abbrev Func (ι : Type) := Cube ι → ℝ

variable {ι : Type} [DecidableEq ι]

def pattern (S : Finset ι) (v : Cube ι) : Func ι :=
  fun x => if ∀ i ∈ S, x i = v i then 1 else 0

def polarity (b : Bool) (f : Func ι) : Func ι :=
  fun x => if b then 1 - f x else f x

inductive Gate (M : ℕ) : ℕ → Func ι → Prop where
  | one : Gate M 0 (fun _ => 1)
  | node {d r : ℕ} (hr : r ≤ M) (S : Finset ι) (v : Cube ι)
      (b : Fin r → Bool) (f : Fin r → Func ι) (child : ∀ i, Gate M d (f i)) :
      Gate M (d+1) (fun x => pattern S v x * ∏ i, polarity (b i) (f i) x)

def Circuit (M d : ℕ) (F : Func ι) : Prop :=
  ∃ (g : Func ι) (b : Bool), Gate M d g ∧ F = polarity b g

def UniformThrough [Fintype ι] (P : Func ι) (q : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ q → ∀ v : Cube ι,
    (∑ x, if ∀ i ∈ S, x i = v i then P x else 0) = (1/2 : ℝ)^S.card

end
end AC
