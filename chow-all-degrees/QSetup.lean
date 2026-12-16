import QHeadTarget
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

variable {ι κ : Type}

def coord (x : Cube ι) (i : Option ι) : ℝ := Option.elim i 1 (fun j => bit (x j))

def icoord (x : Cube ι) (i : Option ι) : ℤ := Option.elim i 1 (fun j => zi (x j))

inductive Poly : (Cube ι → ℝ) → Prop
  | basic (i j : Option ι) : Poly (fun x => coord x i * coord x j)
  | add {p q} (hp : Poly p) (hq : Poly q) : Poly (fun x => p x + q x)
  | scale (a : ℝ) {p} (hp : Poly p) : Poly (fun x => a * p x)

def flatten (P : Cube ι → Cube κ → ℝ) (x : Cube (ι ⊕ κ)) : ℝ :=
  P (x ∘ Sum.inl) (x ∘ Sum.inr)

def paired (P : Cube ι → Cube κ → ℝ) : Prop := Poly (flatten P)

variable [Fintype ι] [Fintype κ]

def aff (a : Option ι → ℝ) (x : Cube ι) : ℝ := ∑ i, a i * coord x i
def iaff (a : Option ι → ℤ) (x : Cube ι) : ℤ := ∑ i, a i * icoord x i

def hull (S : Finset (Cube ι)) (x : Cube ι) : Prop :=
  ∀ a : Option ι → ℝ, (∀ z ∈ S, aff a z = 0) → aff a x = 0

def headPart (u : Option ι × Option ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ e, u e * (coord x e.1 * coord x e.2)

def model (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ)
    (q : Cube κ → ℝ) (x : Cube ι) (y : Cube κ) : ℝ :=
  headPart u x + lin (fun j => aff (a j) x) y + q y

variable [DecidableEq ι] [DecidableEq κ]

def mean2 (P : Cube ι → Cube κ → ℝ) : ℝ :=
  avg (fun x => avg (P x))

def cost (L : ℕ) : ℕ := L * (Nat.log 2 L + 1)

def level (L s : ℕ) : ℕ := 2^(100000*L) * (2^60 * cost L)^s

def allowance (L s : ℕ) : ℕ := 2^45 * cost L * level L s
def room (L s : ℕ) : ℝ := (2:ℝ)^(allowance L s)

/-- One real interpolating form per selected row. A rare row can
use a form that vanishes on the large initial set. -/
structure Selected (L s : ℕ) (S : Finset (Cube ι)) (D : Cube ι → ℕ) : Prop where
  range_s : s ≤ L
  count : S.card ≤ Fintype.card ι + 1
  lo : ∀ x ∈ S, L ≤ D x
  total : (∑ x ∈ S, D x) ≤ 4 * level L s
  rows : ∀ x ∈ S, ∃ a : Option ι → ℝ,
    aff a x ≠ 0 ∧ (∀ z ∈ S, z ≠ x → aff a z = 0) ∧
    (D x = L ∨ err L ≤ prob (fun z => aff a z = 0))

/-- The selected span leaves little weight outside. There is one common
conditional threshold and substantial mass at or above it. -/
structure Stratified (L s : ℕ) (P w : Cube ι → Cube κ → ℝ) (S : Finset (Cube ι))
    (D : Cube ι → ℕ) (t : ℝ) : Prop extends Selected L s S D where
  one : 1 ≤ t
  rows_small : ∀ x ∈ S, err (D x) ≤ prob (fun y => |P x y| ≤ t)
  outside : ∀ x, ¬hull S x → avg (w x) ≤ 2 * err (level L (s+1))
  high : err (8 * level L s) ≤ mean2 (fun x y => if t ≤ |P x y| then w x y else 0)

end
end Chow.Q
