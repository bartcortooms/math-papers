import SharpBase
import Mathlib.Data.Nat.Factorial.Basic

/-! Discrete volume estimates for large dilates and for modular aliases. -/
namespace Chow.Sharp
noncomputable section
open Finset Matrix
open scoped Matrix

def Elementary : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (w : ι → ℝ), (∀ i, 0 ≤ w i) →
    ((Fintype.card β).factorial : ℝ) * (∑ S ∈ layers ι β, ∏ i ∈ S, w i) ≤ (∑ i, w i)^(Fintype.card β)

def CovDet : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (A : Matrix ι (Fin d) ℝ)
    (w : ι → ℝ) (K : ℝ), 0 ≤ K → (∀ i, 0 ≤ w i) →
    (∀ S ∈ layers ι (Fin d), (stack A S).det^2 ≤ K) →
    (d.factorial : ℝ) *
      (Matrix.of fun j k => ∑ i, w i * A i j * A i k).det ≤ K * (∑ i, w i)^d

variable {d : ℕ}

def mix (S : Finset (Vec d)) (N : ℕ) (v : Row d) : Prop :=
  (∃ y ∈ S, ∀ j, v j = (y j : ℝ)) ∨
    (∃ i : Fin d, ∀ j, v j = if j = i then (N:ℝ) else 0)

def cov (S : Finset (Vec d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => (∑ x ∈ S, (x j:ℝ) * (x k:ℝ)) / (S.card:ℝ)

def Entropy : Prop :=
  ∀ (d : ℕ) (S : Finset (Vec d)), S.Nonempty →
    (S.card:ℝ)^2 ≤ (2:ℝ)^(30*d) * (1 + cov S).det

def MixedCount : Prop :=
  ∀ (d N : ℕ) (S : Finset (Vec d)), 0 < N → d ≤ N^2 →
    (∀ A : Matrix (Fin d) (Fin d) ℝ, (∀ i, mix S N (A i)) →
      A.det^2 ≤ (16*(d:ℝ))^d) →
    (S.card:ℝ) ≤ (2:ℝ)^(24*d)

def WeightedRows : Prop :=
  ∀ (d N : ℕ) (A S : Finset (Vec d)) (H : Matrix (Fin d) (Fin d) ℤ),
    0 < N → d ≤ N^2 → N^2 ≤ 4*d → detR H ≠ 0 → (∀ i, H i ∈ A) →
    (∀ M : Matrix (Fin d) (Fin d) ℤ, (∀ i, M i ∈ A) → |detR M| ≤ |detR H|) →
    (∀ z ∈ S, ∃ w : ↥A → ℝ, (∀ y, 0 ≤ w y) ∧ (∑ y, w y) ≤ (N:ℝ) ∧
       ∀ j, (z j:ℝ) = ∑ y, w y * ((y.val j:ℤ):ℝ)) →
    (S.card:ℝ) ≤ (2:ℝ)^(24*d) * |detR H|

def AliasCount : Prop :=
  ∀ (d N : ℕ) (S : Finset (Vec d)) (B : Matrix (Fin d) (Fin d) ℤ),
    0 < N → d ≤ N^2 → N^2 ≤ 4*d → (∀ i j, |B i j| ≤ 1) →
    (∀ z ∈ S, ∃ x : Row d, energy x ≤ 1 ∧ ∀ j, (z j:ℝ) = eval (B j) x) →
    (S.card:ℝ) ≤ (2:ℝ)^(24*d)

end
end Chow.Sharp
