import QSetup

namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

def SelectSpan : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) (v : Cube ι → ℝ),
    1000 ≤ L → Fintype.card ι ≤ 2^(800*L) → (∀ x, 0 ≤ v x ∧ v x ≤ 1) →
    8 * err L ≤ avg v →
    ∃ (s : ℕ) (S : Finset (Cube ι)) (D : Cube ι → ℕ),
      Selected L s S D ∧ (∀ x ∈ S, 2 * err (D x) ≤ v x) ∧
        ∀ x, ¬hull S x → v x ≤ 2 * err (level L (s+1))

def Choose : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L : ℕ) (P w : Cube ι → Cube κ → ℝ),
    1000 ≤ L → Fintype.card ι ≤ 2^(800*L) → (∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) →
    8 * err L ≤ mean2 w → (∀ x y, P x y ≠ 0) →
    err L ≤ mean2 (fun x y => if 1 ≤ |P x y| then w x y else 0) →
    ∃ (s : ℕ) (S : Finset (Cube ι)) (D : Cube ι → ℕ) (t : ℝ),
      Stratified L s P w S D t

def Isolate : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : ℕ) (a : Option ι → ℝ) (x : Cube ι),
    1000 ≤ L → aff a x ≠ 0 → err L ≤ prob (fun z => aff a z = 0) →
    ∃ k : Option ι → ℤ, vecSize k ≤ (L:ℝ)^(10000*L) ∧
      iaff k x ≠ 0 ∧ ∀ z, aff a z = 0 → iaff k z = 0

def Truncate : Prop :=
  ∀ (θ : Type) [Fintype θ] [DecidableEq θ] (V : θ → ℝ)
    (b : θ → ℝ) (K : ℝ), 0 < K → (∀ j, 1 ≤ b j) →
    ∃ U : θ → ℝ, (∀ j, |U j| ≤
      K * ((Fintype.card θ:ℝ)+1)^(Fintype.card θ) * ∏ j, b j) ∧
      ∀ z : θ → ℤ, (∀ j, |(z j:ℝ)| ≤ b j) →
        let p := ∑ j, (z j:ℝ)* V j
        let q := ∑ j, (z j:ℝ)* U j
        (|p| ≤ K → q = p) ∧ (K ≤ p → K ≤ q) ∧ (p ≤ -K → q ≤ -K)

/-- A single conditional slope. -/
def Slope : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ) (u : ℝ) (a : κ → ℝ)
    (q : Cube κ → ℝ) (t : ℝ),
    1000 ≤ D → 1 ≤ t → avg (fun y => (q y)^2) ≤ (2:ℝ)^(1000*D) →
    err D ≤ prob (fun y => |u + lin a y + q y| ≤ t) →
    ∃ (n : ℕ) (k : Fin n → κ → ℤ) (v : Fin n → ℝ) (r : κ → ℝ),
      n ≤ 2*D ∧ (∏ j, vecSize (k j)) ≤ (D:ℝ)^(10000*D) ∧
      energy r ≤ (D:ℝ)^(10000*D) ∧
      ∀ j, a j/t = r j + ∑ l, v l * (k l j:ℝ)

end
end Chow.Q
