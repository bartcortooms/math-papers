import ExpectedBias
import ExpectedSampler

/-! Direct comparison between two uniform field elements and n uniform
bits on an arbitrary signed s-term DNF, including terms wider than w. -/

namespace SmallBias
open Finset
noncomputable section

def Generator : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (ψ : K → ℝ),
    (∀ x y, ψ (x + y) = ψ x * ψ y) → (∃ a, ψ a = -1) →
    ∀ (n s w d : ℕ) (vars : Fin s → Finset (Fin n)) (val : Fin s → Fin n → Bool) (t : ℝ),
      1 ≤ w → (400:ℝ)*w*(∑ i ∈ range (2*w), (1:ℝ)/((i:ℝ)+1))^2 ≤ d →
      0 ≤ t → t ≤ 1 → (n : ℝ) / Fintype.card K ≤ t^2 →
      let bits := fun (u v : K) (i : Fin n) => decide (ψ (v * u ^ i.val) = 1)
      let event := fun x : Fin n → Bool => ∃ j, ∀ i ∈ vars j, x i = val j i
      |(∑ u : K, ∑ v : K, if event (bits u v) then (1:ℝ) else 0) / (Fintype.card K : ℝ)^2 -
        ∑ x, if event x then (1/2:ℝ)^n else 0| ≤ Err w d t + s * ((1/2:ℝ)^w + t^2)

end
end SmallBias
