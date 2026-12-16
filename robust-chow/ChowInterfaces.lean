import ChowTargets

namespace Chow
noncomputable section
open Finset

def sgn (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- Compress a score whose central slab has mass at least 2^(-L).
The inner products on the slab are unchanged, with the same signed unit
margin elsewhere, except on a set of explicitly bounded probability. -/
def Compression : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (L : ℕ),
    1000 ≤ L → err L ≤ prob (fun x => |lin a x| ≤ 1) →
    ∃ (b : ι → ℝ) (bad : Cube ι → Prop),
      energy b ≤ (L:ℝ)^(200*L) ∧ prob bad ≤ 1 / (L:ℝ)^(1000*L) ∧
      ∀ x, ¬bad x →
       (|lin a x| ≤ 1 → lin b x = lin a x) ∧
       (1 ≤ lin a x → 1 ≤ lin b x) ∧ (lin a x ≤ -1 → lin b x ≤ -1)

/-- A finite quantile version of robust Chow before selecting the scale. -/
def SlabChow : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (g : Cube ι → ℝ) (L : ℕ),
    1000 ≤ L → (∀ x, |g x| ≤ 1) →
    err L ≤ prob (fun x => |lin a x| ≤ 1) →
    prob (fun x => |lin a x| < 1) ≤ err L →
    let D : Cube ι → ℝ := fun x => sgn (lin a x) - g x
    8 * err L ≤ avg (fun x => |D x|) →
    1 ≤ (L:ℝ)^(300*L) * energy (corr D)

def HomogeneousChow : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (g : Cube ι → ℝ) (L : ℕ),
    1000 ≤ L → (∀ x, |g x| ≤ 1) → (∀ x, lin a x ≠ 0) →
    let D : Cube ι → ℝ := fun x => sgn (lin a x) - g x
    8 * err L ≤ avg (fun x => |D x|) →
    1 ≤ (L:ℝ)^(300*L) * energy (corr D)

def RobustChow : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) (g : Cube ι → ℝ) (L : ℕ),
    1000 ≤ L → (∀ x, |g x| ≤ 1) →
    let D : Cube ι → ℝ := fun x => sgn (lin a x - t) - g x
    8 * err L ≤ avg (fun x => |D x|) →
    1 ≤ (L:ℝ)^(300*L) * ((avg D)^2 + energy (corr D))

/-- The arithmetic combining the two uses of lattice counting. -/
def Determinants : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ)
    (A : Finset (Vec d)) (H : Matrix (Fin d) (Fin d) ℤ) (V : Matrix (Fin d) (Fin d) ℝ),
    1000 ≤ L → d ≤ L →
    (∀ y, prob (fun x => view B x = y) ≤ (L:ℝ)^(10*L) * |V.det|) →
    (A.card : ℝ) ≤ 3^d * |detR H| →
    err L / 2 ≤ prob (fun x => view B x ∈ A) →
    1 ≤ (L:ℝ)^(15*L) * (|detR H| * |V.det|)

/-- A typical set for all the low-energy directions. -/
def Typical : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ)
    (V : Matrix (Fin d) (Fin d) ℝ) (r : ι → ℝ), 1000 ≤ L → d ≤ L →
    basisRows B → energy r ≤ (2:ℝ)^(20*L) →
    (∀ j, energy (liftW B (V j)) ≤ (L:ℝ)^10) →
    ∃ (S : Finset (Vec d)) (bad : Cube ι → Prop), spans S ∧
      (∀ y ∈ S, ∀ j, |eval y (V j)| ≤ (L:ℝ)^9) ∧
      prob bad ≤ 1 / (L:ℝ)^(1000*L) ∧ prob bad ≤ err L / 2 ∧
      (∀ x, ¬bad x → view B x ∈ S ∧ |lin r x| + 1 ≤ (2:ℝ)^(20*L))

end
end Chow
