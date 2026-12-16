import QFeatureTarget
import ExpectedQuadratic

namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

variable {ι κ θ : Type}

def placed (e : ι ⊕ κ ≃ θ) (x : Cube ι) (y : Cube κ) : Cube θ :=
  Sum.elim x y ∘ e.symm

def Split : Prop :=
  ∀ (θ : Type) [Fintype θ] [DecidableEq θ] (L : ℕ) (c : ℝ) (v : θ → ℝ)
    (M : θ → θ → ℝ) (H : Finset θ), 1000 ≤ L → valid M →
    H.card ≤ 2^(800*L) → (∑ i ∈ Hᶜ, ∑ j ∈ Hᶜ, (M i j)^2) ≤ (2:ℝ)^(800*L) →
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype κ) (_ : DecidableEq κ)
      (e : ι ⊕ κ ≃ θ) (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ)
      (q : Cube κ → ℝ), Fintype.card ι ≤ 2^(800*L) ∧ smallQuad L q ∧
        ∀ x y, score c v M (placed e x y) = model u a q x y

def Normalize : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ)
    (c : ℝ) (a : ι → ℝ) (M : ι → ι → ℝ), 1000 ≤ L → valid M →
    ∃ (c' : ℝ) (a' : ι → ℝ) (M' : ι → ι → ℝ), valid M' ∧
      (∀ x, score c' a' M' x ≠ 0) ∧ (∀ x, sgn (score c a M x) = sgn (score c' a' M' x)) ∧
      err L ≤ prob (fun x => |score c' a' M' x| ≤ 1) ∧
      prob (fun x => |score c' a' M' x| < 1) ≤ err L

def params {ι : Type} [Fintype ι] [DecidableEq ι] (D : Cube ι → ℝ) : ℝ :=
  ∑ S : Finset ι, if S.card ≤ 2 then
    (avg (fun x => D x * ∏ i ∈ S, bit (x i)))^2 else 0

def Duality : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D T : Cube ι → ℝ),
    Poly T → (avg (fun x => D x * T x))^2 ≤ params D * avg (fun x => (T x)^2)

def Detect : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L s : ℕ) (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ)
    (q : Cube κ → ℝ) (S : Finset (Cube ι)) (D : Cube ι → ℕ) (t : ℝ)
    (w : Cube ι → Cube κ → ℝ),
    1000 ≤ L → Fintype.card ι ≤ 2^(800*L) → smallQuad L q →
    (∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) →
    Stratified L s (model u a q) w S D t →
    ∃ T : Cube ι → Cube κ → ℝ, paired T ∧
      let g := fun x y => sgn (model u a q x y) * w x y
      let b := mean2 (fun x y => g x y * T x y)
      0 < b ∧ (err (level L (L+1)))^2 * mean2 (fun x y => (T x y)^2) ≤ b^2

end
end Chow.Q
