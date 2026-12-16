import QShortTarget

/-! A quadratic small-ball implies a bounded residual quadratic. -/
namespace Chow.Q
noncomputable section
open Finset Matrix
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def valid (M : ι → ι → ℝ) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, M i j = M j i

def quad (M : ι → ι → ℝ) (x : Cube ι) : ℝ :=
  (∑ i, ∑ j, M i j * bit (x i) * bit (x j)) / 2

def score (c : ℝ) (a : ι → ℝ) (M : ι → ι → ℝ) (x : Cube ι) : ℝ :=
  c + lin a x + quad M x

def onCut (M : ι → ι → ℝ) (m : Cube ι) (i j : ι) :=
  if m i = true ∧ m j = false then M i j else 0

def crossing (A : ι → ι → ℝ) (z : Cube ι × Cube ι) (j : ι) : ℝ :=
  ∑ i, A i j * (bit (z.1 i) - bit (z.2 i))

def crosses (R : ℕ) (A : ι → ι → ℝ) : Prop :=
  ∃ G : Finset (Cube ι × Cube ι),
    (Fintype.card (Cube ι):ℝ)^2 ≤ R * (G.card:ℝ) ∧
    ∀ z ∈ G, (∑ j, min ((crossing A z j)^2) 1) ≤ (R:ℝ)

def TwoCopies : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) (a : ι → ℝ) (M : ι → ι → ℝ)
    (L : ℕ), 1000 ≤ L → valid M → err L ≤ prob (fun x => |score c a M x| ≤ 1) →
    ∀ m : Cube ι, crosses (2^(100*L)) (onCut M m)

def VectorBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) (A : ι → ι → ℝ)
    (J : Finset ι) (G : Finset (Cube ι × Cube ι)), 2^30 ≤ R →
    (Fintype.card (Cube ι):ℝ)^2 ≤ 2*(R:ℝ)*G.card →
    (∀ z ∈ G, (∑ j ∈ J, (crossing A z j)^2) ≤ (R:ℝ)) →
    (∑ i, min (∑ j ∈ J, (A i j)^2) (R:ℝ)) ≤ (R:ℝ)^4

def capacity (R : ℕ) (A w : ι → ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j ∧ w i j ≤ (A i j)^2) ∧
  (∀ i, (∑ j, w i j) ≤ (R:ℝ)) ∧ ∀ j, (∑ i, w i j) ≤ (R:ℝ)

def Rectangular : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) (A w : ι → ι → ℝ),
    2^30 ≤ R → crosses R A → capacity R A w →
    (∑ i, ∑ j, w i j) ≤ (R:ℝ)^6

def Head : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) (a : ι → ℝ)
    (M : ι → ι → ℝ) (L : ℕ),
    1000 ≤ L → valid M → err L ≤ prob (fun x => |score c a M x| ≤ 1) →
    ∃ H : Finset ι, H.card ≤ 2^(800*L) ∧
      (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, (M i j)^2) ≤ (2:ℝ)^(800*L)

end
end Chow.Q
