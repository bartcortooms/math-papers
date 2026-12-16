import QStageTarget
import ExpectedDegrees
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset

namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type}

def chi (S : Finset ι) (x : Cube ι) : ℝ := ∏ j ∈ S, bit (x j)

/-- Polynomial functions on the cube, including constants. -/
inductive Poly (d : ℕ) : (Cube ι → ℝ) → Prop
  | zero : Poly d (fun _ => 0)
  | term (S : Finset ι) (hS : S.card ≤ d) : Poly d (chi S)
  | add {p q} (hp : Poly d p) (hq : Poly d q) : Poly d (fun x => p x + q x)
  | scale (a : ℝ) {p} (hp : Poly d p) : Poly d (fun x => a * p x)

variable [DecidableEq ι]

/-- Freeze the coordinates in H at x, fill the others from y. -/
def mix (H : Finset ι) (x y : Cube ι) : Cube ι :=
  fun i => if i ∈ H then x i else y i

def wt (w : Cube ι → ℝ) : Prop := ∀ x, 0 ≤ w x ∧ w x ≤ 1

variable [Fintype ι]

def mom (p : Cube ι → ℝ) (S : Finset ι) : ℝ := avg (fun x => p x * chi S x)
def ms (p : Cube ι → ℝ) : ℝ := avg (fun x => (p x)^2)
def cond (H : Finset ι) (p : Cube ι → ℝ) (x : Cube ι) : ℝ := avg (fun y => p (mix H x y))

def Test (d : ℕ) (p w : Cube ι → ℝ) (h : ℕ) : Prop :=
  ∃ T : Cube ι → ℝ, Poly d T ∧ ms T ≤ (2:ℝ)^(2*h) ∧
    err h ≤ avg (fun x => (sgn (p x) * w x) * T x)

/-- A concentration estimate for coefficients of highest degree. -/
def tailMass (t : ℕ) (H : Finset ι) (p : Cube ι → ℝ) : ℝ :=
  ∑ S : Finset ι, if S.card = t ∧ Disjoint S H then (mom p S)^2 else 0

def HeadAt (t a : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : Cube ι → ℝ) (L : ℕ),
    1000 ≤ L → Poly t p → err L ≤ prob (fun x => |p x| ≤ 1) →
    ∃ H : Finset ι, H.card ≤ 2^(a*L) ∧ tailMass t H p ≤ (2:ℝ)^(a*L)

def TailLemma : Prop := ∀ t : ℕ, 0 < t → ∃ a : ℕ, HeadAt t a

def budget (j : ℕ) : ℝ := (3-err j) * err j

def AtMass (d j b : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p w : Cube ι → ℝ),
    Poly d p → wt w → budget j ≤ avg w → Test d p w b

def Diffuse (w : Cube ι → ℝ) (U : ℕ) : Prop :=
  ∀ (a : Option ι → ℝ) (x : Cube ι), Q.aff a x ≠ 0 →
    err (6*U) < avg (fun z => if Q.aff a z = 0 then 0 else w z)

def Hyperplane : Prop :=
  ∀ (d j U : ℕ), 2*(j+1)+10 ≤ U → AtMass d j U →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p w : Cube ι → ℝ),
    Poly d p → wt w → budget (j+1) ≤ avg w → ¬ Diffuse w U →
    Test d p w (U+4)

/-- The polynomial has degree at most t in variables outside H. -/
def TailDeg (t : ℕ) (H : Finset ι) (q : Cube ι → ℝ) : Prop :=
  ∀ S : Finset ι, t < (S \ H).card → mom q S = 0

end
end Chow.Deg
