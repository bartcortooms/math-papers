import ExpectedGenerator
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean

/-! A concrete field-size threshold suffices for error 0.1. The
number of bits in a field element is logarithmic in its cardinality. -/
namespace SmallBias
open Finset
noncomputable section

def scale (s : ℕ) : ℝ :=
  let w := Nat.log 2 s + 6
  let d := ⌈(400:ℝ)*w*(1 + Real.log (2*(w:ℝ)))^2 + 65536*w⌉₊
  let D := 2*d+2*w
  512 * (1 + s + 2 * (((2*w+1:ℕ):ℝ) * 2^(3*D) * (2 * (128*(w:ℝ))^D)))

def Tenth : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (ψ : K → ℝ),
    (∀ x y, ψ (x + y) = ψ x * ψ y) → (∃ a, ψ a = -1) →
    ∀ (n s : ℕ) (vars : Fin s → Finset (Fin n)) (val : Fin s → Fin n → Bool),
      (n : ℝ) * (scale s)^2 ≤ Fintype.card K →
      let bits := fun (u v : K) (i : Fin n) => decide (ψ (v * u ^ i.val) = 1)
      let event := fun x : Fin n → Bool => ∃ j, ∀ i ∈ vars j, x i = val j i
      |(∑ u : K, ∑ v : K, if event (bits u v) then (1:ℝ) else 0) / (Fintype.card K : ℝ)^2 -
        ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ 1/10

end
end SmallBias
