import ChowLowerTarget
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Finite interfaces for sharp examples in all dimensions. -/
namespace Chow.Exact
noncomputable section
open Finset
open scoped Classical

variable {ι α : Type} [Fintype ι] [Fintype α]

def positiveRows (a : ι → ℝ) (x : α → Cube ι) : Prop :=
  (∀ i, 0 < lin a (x i)) ∧ ∀ j, |∑ i, bit (x i j)| = 1

def block (m C : ℕ) : Prop :=
  ∃ (ι α : Type) (_ : Fintype ι) (_ : Fintype α) (a : ι → ℝ) (x : α → Cube ι),
    Fintype.card ι = m ∧ Fintype.card α = C ∧ positiveRows a x

def PowerBlock : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 1 ≤ C ∧ block (2^k) C ∧ 2^(k*2^k) ≤ 2^(4*2^k) * C^2

def Minimize : Prop :=
  ∀ (ι α : Type) [Fintype ι] [Fintype α] (a : ι → ℝ) (x : α → Cube ι),
    1 ≤ Fintype.card α → positiveRows a x →
    ∃ (h : ι → ℝ) (j : α), (∀ i, 1 ≤ lin h (x i)) ∧ lin h (x j) = 1

def Glue : Prop :=
  ∀ (a b C D : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ C → 1 ≤ D →
    block a C → block b D → ∃ E, 1 ≤ E ∧ block (a+b) E ∧ C * D ≤ 2 * E

def Whole : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C, 1 ≤ C ∧ block m C ∧ m^m ≤ 2^(16*m) * C^2

def BooleanFlip : Prop :=
  ∀ m C : ℕ, 1 ≤ m → 1 ≤ C → block m C →
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → ℝ) (g : Cube κ → ℝ),
    (∀ x, |g x| = 1) ∧
    let D := fun x => sgn (lin a x) - g x
    2 ≤ (2:ℝ)^m * avg (fun x => |D x|) ∧
    ((C:ℝ) * (2:ℝ)^m)^2 * ((avg D)^2 + energy (corr D)) ≤ 16 * (m:ℝ)

def Fourth : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ),
    avg (fun x => (lin a x)^4) ≤ 3 * (energy a)^2

def Majority : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (v : Fin N → ℤ) (t : ℝ),
    prob (fun z => sgn (t + lin (fun i => (v i:ℝ)) z) ≠
       sgn (lin (fun _ : Fin N => (1:ℝ)) z)) ≤ 1 / 1024 →
    (N:ℝ) ≤ 16 * energy (fun i => (v i:ℝ))

def Margin : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (t : ℝ) (s : ℝ),
    0 < energy v → |s| = 1 →
    prob (fun z => sgn (t + lin v z) ≠ s) ≤ 1 / 1024 →
    0 ≤ s * t ∧ energy v ≤ 4 * (s * t)^2

def SupportWeight : Prop :=
  ∀ (ι α : Type) [Fintype ι] [Fintype α] (a : ι → ℝ) (x : α → Cube ι),
    1 ≤ Fintype.card ι → 1 ≤ Fintype.card α → positiveRows a x →
    ∀ (w : ι → ℤ) (t : ℝ) (E : ℝ), 0 < E →
    (∀ i, ∀ b : Bool, 0 ≤ bit b * (t + bit b * lin (fun j => (w j:ℝ)) (x i)) ∧
      E ≤ 4 * (bit b * (t + bit b * lin (fun j => (w j:ℝ)) (x i)))^2) →
    ∃ j, (Fintype.card α:ℝ)^2 * E ≤
      4 * (Fintype.card ι:ℝ)^2 * (w j:ℝ)^2

def Selector : Prop :=
  ∀ (m C N : ℕ), 1 ≤ m → 1 ≤ C → 1 ≤ N → block m C →
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (a : κ → ℝ) (s : ℝ),
    Fintype.card κ = m + N + 1 ∧
    ∀ (w : κ → ℤ) (t : ℝ),
    prob (fun x => sgn (lin (fun i => (w i:ℝ)) x - t) ≠ sgn (lin a x - s)) ≤
      1 / (2:ℝ)^(m+11) →
    ∃ j, (C:ℝ)^2 * (N:ℝ) ≤ 64 * (m:ℝ)^2 * (w j:ℝ)^2

end
end Chow.Exact
