import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.CharP.Defs

/-! A bound expressed in bits. Two b-bit strings are interpreted in a binary
field with addition given by XOR. Any coordinate j can be used. -/
namespace SmallBias
open Finset
noncomputable section

def halfSeed (n s : ℕ) : ℕ :=
  let w := Nat.log 2 s + 6
  let l := Nat.log 2 (2*w) + 1
  let D := 2*(400*w*(1+l)^2 + 65536*w) + 2*w
  Nat.log 2 n + 1 + 2*(11 + (w+l+3*D+1+(7+l)*D))

def BinarySeed : Prop :=
  ∀ (n s b : ℕ), halfSeed n s ≤ b →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (e : (Fin b → Bool) ≃ K),
    (∀ x y : K, ∀ i, e.symm (x+y) i = (e.symm x i ^^ e.symm y i)) →
    ∀ (j : Fin b) (vars : Fin s → Finset (Fin n)) (val : Fin s → Fin n → Bool),
      let bits := fun (u v : Fin b → Bool) (i : Fin n) =>
        !(e.symm (e v * e u ^ i.val) j)
      let event := fun x : Fin n → Bool => ∃ a, ∀ i ∈ vars a, x i = val a i
      |(∑ u : Fin b → Bool, ∑ v : Fin b → Bool,
          if event (bits u v) then (1:ℝ) else 0) / ((2:ℝ)^b)^2 -
        ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ 1/10

end
end SmallBias
