import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

namespace Witness
noncomputable section
open Finset

def tc (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*t
  | n+2 => 4*t*tc t (n+1) - tc t n

structure Grid (W : ℕ) where
  size : ℕ
  node : Fin size → ℝ
  wt : ℕ → Fin size → ℝ
  small : ∀ s, |node s| ≤ 1/2
  norm : ∀ k, k ≤ W → (∑ s, |wt k s|) ≤ 2
  dual : ∀ k j, k ≤ W → j ≤ W →
    (∑ s, wt k s * tc (node s) j) = if j = k then 1 else 0

def GridExists : Prop := ∀ W, Nonempty (Grid W)

def GridVanish : Prop :=
  ∀ {W : ℕ} (g : Grid W) {k j : ℕ}, k ≤ W → j < k →
    (∑ s, g.wt k s * (g.node s)^j) = 0

def PostExists : Prop :=
  ∀ {W : ℕ} (g : Grid W) (a b : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    ∃ post : ℕ → ℝ, (∀ k, k ≤ W → |post k| ≤ 2^a * 9^k) ∧
    ∀ j : ℕ, j ≤ W →
      (∑ k ∈ range (W+1), post k * ∑ s, g.wt k s * (1 - δ + δ * g.node s)^j) =
        δ^b * ((j+a).choose b : ℝ)
end
end Witness
