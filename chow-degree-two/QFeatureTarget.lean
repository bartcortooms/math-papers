import QStageTarget

namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

def coeffParam (L m d : ℕ) := if d = L then L + m + 1 else L
def radius (L m d : ℕ) : ℝ :=
  (coeffParam L m d : ℝ)^(10000*coeffParam L m d)
def rowCost (L m d : ℕ) : ℝ :=
  (radius L m d)^(2*d) * (d:ℝ)^(10000*d)

def Budget : Prop :=
  ∀ (σ : Type) [Fintype σ] (L m s : ℕ) (D n : σ → ℕ),
    1000 ≤ L → s ≤ L → m ≤ 2^(800*L) → Fintype.card σ ≤ m+1 →
    (∀ i, L ≤ D i) → (∑ i, D i) ≤ 4 * level L s → (∀ i, n i ≤ 2*D i) →
    let N := (m+1)*(m+1) + ∑ i, n i
    ((N:ℝ)+1)^N ≤ room L s ∧
    (∏ i, rowCost L m (D i)) ≤ room L s ∧
    (∀ i, rowCost L m (D i) ≤ room L s) ∧
    (2:ℝ)^(1000*L) ≤ room L s ∧ (m:ℝ)+1 ≤ room L s ∧ 4 ≤ room L s

def smallQuad {κ : Type} [Fintype κ] [DecidableEq κ] (L : ℕ) (q : Cube κ → ℝ) :=
  Poly q ∧ avg (fun y => (q y)^2) ≤ (2:ℝ)^(1000*L)

def Features : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L s : ℕ) (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ)
    (q : Cube κ → ℝ) (S : Finset (Cube ι)) (D : Cube ι → ℕ) (t : ℝ),
    1000 ≤ L → Fintype.card ι ≤ 2^(800*L) → smallQuad L q →
    Selected L s S D → 1 ≤ t →
    (∀ x ∈ S, err (D x) ≤ prob (fun y => |model u a q x y| ≤ t)) →
    ∃ (θ : Type) (_ : Fintype θ) (_ : DecidableEq θ) (V b : θ → ℝ)
      (Z : Cube ι → Cube κ → θ → ℤ) (R : Cube ι → Cube κ → ℝ),
      (∀ j, 1 ≤ b j) ∧ (∀ x y j, |(Z x y j:ℝ)| ≤ b j) ∧
      ((Fintype.card θ:ℝ)+1)^(Fintype.card θ) ≤ room L s ∧
      (∏ j, b j) ≤ room L s ∧
      (∀ j, paired (fun x y => (Z x y j : ℝ))) ∧ paired R ∧
      mean2 (fun x y => (R x y)^2) ≤ (room L s)^6 ∧
      ∀ x, hull S x → ∀ y, model u a q x y / t = R x y + ∑ j, (Z x y j:ℝ) * V j

end
end Chow.Q
