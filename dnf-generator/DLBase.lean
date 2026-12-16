import DLBessel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Common definitions for bounded independence of the first matching rule. -/
namespace DL
noncomputable section
open Finset
def harm (n : ℕ) : ℝ := ∑ i ∈ range n, (1:ℝ) / ((i : ℝ) + 1)
def diff (φ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => φ j
  | h+1, j => diff φ h (j-1) - diff φ h j

abbrev Bits (α : Type) := α → Bool
abbrev Res (α : Type) := α → Option Bool
variable {α : Type} [Fintype α] [DecidableEq α]

structure Rules (α : Type) (m w : ℕ) where
  vars : Fin m → Finset α
  val : Fin m → Bits α
  width : ∀ i, (vars i).card ≤ w
  win : Bits α → Fin m
  hit : ∀ x, ∀ i ∈ vars (win x), x i = val (win x) i
  first : ∀ x j, (∀ i ∈ vars j, x i = val j i) → win x ≤ j

def fill (r : Res α) (x : Bits α) : Bits α := fun i => (r i).getD (x i)
def sgn (b : Bool) : ℝ := if b then 1 else -1
def bit (b : Bool) : ℝ := if b then 1 else 0
def bm (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def law (p : α → ℝ) (x : Bits α) : ℝ := ∏ i, bm (p i) (x i)
def xi (p : ℝ) (b : Bool) : ℝ := (bit b - p) / Real.sqrt (p*(1-p))
def char (p : α → ℝ) (S : Finset α) (x : Bits α) : ℝ := ∏ i ∈ S, xi (p i) (x i)
def fc (P : Bits α → ℝ) (p : α → ℝ) (f : Bits α → ℝ) (S : Finset α) : ℝ :=
  ∑ x, P x * (f x * char p S x)
def walsh (f : Bits α → ℝ) (S : Finset α) : ℝ :=
  ∑ x, law (fun _ => 1/2) x * (f x * ∏ i ∈ S, sgn (x i))
def star (ρ p : ℝ) : ℝ := 2*ρ*min p (1-p)
def rm (ρ p : ℝ) : Option Bool → ℝ
  | none => star ρ p
  | some b => bm p b - star ρ p / 2
def rlaw (ρ : ℝ) (p : α → ℝ) (r : Res α) : ℝ := ∏ i, rm ρ (p i) (r i)
def tau (ρ p : ℝ) : ℝ := star ρ p / (4*p*(1-p))
def Local (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ) : Prop :=
  ∀ s : Finset α, s.card ≤ k → ∀ u : α → Bool → ℝ,
    (∑ x, P x * ∏ i ∈ s, u i (x i)) = ∏ i ∈ s, ((1-p i)*u i false + p i*u i true)

def GoodDegree {m w : ℕ} (R : Rules α m w) (r : Res α) (d : ℕ) : Prop :=
  ∀ (f : Fin m → ℝ) (S : Finset α), d < S.card →
    walsh (fun x => f (R.win (fill r x))) S = 0

def masked (T : Bits α → Finset α) (b : Bits α → ℝ) (A : Finset α) (x : Bits α) : ℝ :=
  if A ⊆ T x then b x else 0

def budget (P : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b : Bits α → ℝ) (d D w : ℕ) (u : ℝ) : Prop :=
  ∀ i : ℕ, (∑ A : Finset α, if A.card = i then
    ∑ S : Finset α, if d < S.card ∧ S.card ≤ D then (fc P p (masked T b A) S)^2 else 0
    else 0) ≤ u^2 * (w.choose i : ℝ)
end
end DL
