import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Basic

/-! Simultaneous derivative estimate of witness.md, §§1–5.
A bit true denotes +1. All measures are given by their masses. -/
namespace Witness
noncomputable section
open Finset
abbrev Bits (ι : Type) := ι → Bool
abbrev Fn (ι : Type) := Bits ι → ℝ
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sign (x : Bool) : ℝ := if x then 1 else -1
def shift (x v : Bits ι) : Bits ι := fun i => x i == v i
def chi (U : Finset ι) (x : Bits ι) : ℝ := ∏ j ∈ U, sign (x j)
def fair (ι : Type) [Fintype ι] : ℝ := ∏ _i : ι, (1/2 : ℝ)
def hat (g : Fn ι) (U : Finset ι) : ℝ := ∑ x, fair ι * g x * chi U x
def mask (p : ℝ) (R : Finset ι) : ℝ := ∏ j : ι, if j ∈ R then p else 1-p
def setBit (x : Bits ι) (i : ι) (v : Bool) : Bits ι := Function.update x i v

/-- A decision tree of depth at most d on the subcube with free bits R.
A query removes its coordinate, so no path queries it twice. -/
inductive Easy (f : Fn ι) : Bits ι → Finset ι → ℕ → Prop where
  | leaf {x R d} (h : ∀ y : Bits ι, (∀ j, j ∉ R → y j = x j) → f y = f x) :
      Easy f x R d
  | query {x R d} (i : ι) (hi : i ∈ R)
      (child : ∀ v, Easy f (setBit x i v) (R.erase i) d) : Easy f x R (d+1)

open scoped Classical in
def bad (f : Fn ι) (d : ℕ) (x : Bits ι) (R : Finset ι) : ℝ :=
  if Easy f x R d then 0 else 1

def Match (P : Fn ι) (q : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ q → ∀ v : Bits ι,
    (∑ x, if ∀ j ∈ S, x j = v j then P x else 0) = (1/2 : ℝ)^S.card

def Approx (P f g : Fn ι) (L : ℕ) : Prop :=
  ∀ v : Bits ι, (∑ x, P x * (g (shift x v) - f (shift x v))^2) ≤
    Real.exp (-200 * (L : ℝ)) ^ 2

def Joint (P f : Fn ι) (L : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ 2*L → ∀ v : Fin s → Bits ι,
    |(∑ x, P x * ∏ j, f (shift x (v j))) -
      (∑ x, fair ι * ∏ j, f (shift x (v j)))| ≤ Real.exp (-200 * (L : ℝ))

def Restricted (f : Fn ι) (L W : ℕ) (α η : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 2*η*L/W →
    (∑ x, fair ι * ∑ R, mask p R * bad f ⌊α * L⌋₊ x R) ≤ Real.exp (-200 * (L : ℝ))

def low (g : Fn ι) (W : ℕ) : Prop := ∀ U : Finset ι, W < U.card → hat g U = 0

def marked (g : Fn ι) (A : Finset ι) (b : ℕ) (x : Bits ι) : ℝ :=
  ∑ U : Finset ι, if A ⊆ U then hat g U * chi U x * (U.card.choose b : ℝ) else 0

def energy (g : Fn ι) (a b : ℕ) (x : Bits ι) : ℝ :=
  ∑ A : Finset ι, if A.card = a then (marked g A b x)^2 else 0

def Simultaneous (α η C : ℝ) : Prop :=
  ∀ {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    (L W : ℕ) (P : Fn ι) (f g : I → Fn ι),
    1 ≤ L → L ≤ W → (Fintype.card I : ℝ) ≤ Real.exp (2 * L) →
    (∀ x, 0 ≤ P x) → (∑ x, P x) = 1 → Match P (2*W) →
    (∀ i x, f i x = 0 ∨ f i x = 1) → (∀ i, low (g i) W) →
    (∀ i, Approx P (f i) (g i) L) →
    (∀ i, Joint P (f i) L) →
    (∀ i, Restricted (f i) L W α η) →
    ∀ a b : ℕ, 1 ≤ a+b →
      (∑ x, P x * univ.sup' univ_nonempty (fun i => energy (g i) a b x)) ≤
        (C * W / ((a+b : ℕ) : ℝ))^(a+2*b)

def Statement : Prop := ∃ C : ℝ, 0 < C ∧ Simultaneous (Real.exp (-210)) (Real.exp (-300)) C
end
end Witness
