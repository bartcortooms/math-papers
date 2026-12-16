import SharpBase
import ChowGrid
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite proof of the short integer directions lemma. -/
namespace Chow.Q
noncomputable section
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {d : ℕ}

def ann (E : Finset (Vec d)) : Submodule ℝ (Row d) where
  carrier := { v | ∀ y ∈ E, eval y v = 0 }
  add_mem' := by
    intro x y hx hy z hz
    simp only [eval, Pi.add_apply, mul_add, sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx z hz) (hy z hz)).trans (zero_add _)
  zero_mem' := by intro z _; simp [eval]
  smul_mem' := by
    intro a x hx z hz
    simp only [eval, Pi.smul_apply, smul_eq_mul, mul_left_comm (z _ : ℝ) a, ← mul_sum]
    exact mul_eq_zero_of_right _ (hx z hz)

def realVec (x : Vec d) : Row d := fun j => (x j : ℝ)

def intLift (B : Matrix ι (Fin d) ℤ) (x : Vec d) : ι → ℤ := B *ᵥ x

def sqLift (B : Matrix ι (Fin d) ℤ) (x : Vec d) : ℝ := energy (liftW B (realVec x))

def vecSize (k : ι → ℤ) : ℝ := 1 + ∑ i, |(k i:ℝ)|

/-- Count a large fiber by factoring an integer pairing. -/
def Dual : Prop :=
  ∀ (d : ℕ) (E F : Finset (Vec d)) (A : ℝ),
    1 ≤ A → F.Nonempty → E.Nonempty → spans F →
    (∀ y ∈ E, ∀ x ∈ F, |eval y (realVec x)| ≤ A) →
    ∃ G : Finset (Vec d), G.Nonempty ∧ G ⊆ F ∧
      (∀ x ∈ G, ∀ z ∈ G, realVec (x-z) ∈ ann E) ∧
      (F.card:ℝ) * E.card ≤ G.card * (10*(d+1:ℝ)*A)^(d - Module.finrank ℝ (ann E))

/-- Control the product of successive lengths just with parity classes. -/
def Pack : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    (B : Matrix ι (Fin d) ℤ) (E G : Finset (Vec d)) (R : ℝ),
    basisRows B → 1 ≤ R → G.Nonempty →
    (∀ x ∈ G, ∀ z ∈ G, realVec (x-z) ∈ ann E) →
    (∀ x ∈ G, ∀ z ∈ G, sqLift B (x-z) ≤ R^2) →
    (0 < Module.finrank ℝ (ann E) → (2*R)^(Module.finrank ℝ (ann E) - 1) < G.card) →
    ∃ (s : ℕ) (k : Fin s → Vec d), s ≤ d ∧
      ((G.card : ℝ)^2 * ∏ j, vecSize (intLift B (k j))) ≤ (4*R)^(2*Module.finrank ℝ (ann E)) ∧
      ∀ v ∈ ann E, ∃ t : Fin s → ℝ, ∀ i, v i = ∑ j, t j * (k j i:ℝ)


/-- Scaled integer frequencies and a common central set. -/
def Clouds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ)
    (B : Matrix ι (Fin d) ℤ) (v : Row d),
    1000 ≤ L → d ≤ L → small B L → basisRows B →
    err L / 2 ≤ prob (fun x => eval (view B x) v = 0) →
    ∃ (E F : Finset (Vec d)) (N : ℝ), E.Nonempty ∧ F.Nonempty ∧ spans F ∧
      v ∈ ann E ∧ (L:ℝ)^(100*L) ≤ N ∧
      N^d ≤ (L:ℝ)^(20*L) * E.card * F.card ∧
      (∀ y ∈ E, ∀ x ∈ F, |eval y (realVec x)| ≤ N * (L:ℝ)^15) ∧
      (∀ x ∈ F, ∀ z ∈ F, sqLift B (x-z) ≤ (N * (L:ℝ)^10)^2)

/-- The generator lengths include an extra 1 for convenience. -/
def Short : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (L : ℕ),
    1000 ≤ L → err L ≤ prob (fun x => |lin a x| ≤ 1) →
    ∃ (s : ℕ) (k : Fin s → ι → ℤ) (t : Fin s → ℝ) (r : ι → ℝ),
      s ≤ L ∧ (∏ j, vecSize (k j)) ≤ (L:ℝ)^(1000*L) ∧
      energy r ≤ (L:ℝ)^(1000*L) ∧
      ∀ i, a i = r i + ∑ j, t j * (k j i:ℝ)

end
end Chow.Q
