import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Public statement of the finite transfer theorem. The analytic input is
a bound on a single Fourier layer of formulas. No approximation in the
nonproduct law is assumed. The proof of the Fourier bound is external. -/
namespace Boundary
open Finset
noncomputable section

abbrev Cube (n : ℕ) := Fin n → Bool

inductive Form (n : ℕ) where
  | one
  | var (i : Fin n)
  | neg (F : Form n)
  | both (F G : Form n)

variable {n : ℕ}

def Form.eval : Form n → Cube n → ℝ
  | .one, _ => 1
  | .var i, x => if x i then 1 else 0
  | .neg F, x => 1 - F.eval x
  | .both F G, x => F.eval x * G.eval x

def Form.size : Form n → ℕ
  | .one => 0
  | .var _ => 1
  | .neg F => F.size
  | .both F G => F.size + G.size

/-- Count a chain of adjacent AND nodes as one unbounded gate. With
'openGate' true the enclosing conjunction has already been counted.
Negation is free but prevents merging across the negated edge. -/
def Form.depth : Form n → Bool → ℕ
  | .one, _ => 0
  | .var _, _ => 0
  | .neg F, _ => F.depth false
  | .both F G, openGate =>
      max (F.depth true) (G.depth true) + (if openGate then 0 else 1)

def mass (p : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

def character (p : Fin n → ℝ) (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, (((if x i then 1 else 0) - p i) / Real.sqrt (p i * (1-p i)))

def fourier (p : Fin n → ℝ) (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x, mass p x * (f x * character p S x)

def approx (p : Fin n → ℝ) (k : ℕ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), if S.card ≤ k then fourier p f S * character p S x else 0

def Matches (p : Fin n → ℝ) (P : Cube n → ℝ) (r : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ r → ∀ v : Cube n,
    (∑ x, if ∀ i ∈ s, x i = v i then P x else 0) =
      ∏ i ∈ s, (if v i then p i else 1 - p i)

def LayerBound (p : Fin n → ℝ) (k d m : ℕ) (δ : ℝ) : Prop :=
  ∀ G : Form n, G.size ≤ m → G.depth false ≤ d →
    (∑ S : Finset (Fin n), if S.card = k then (fourier p G.eval S)^2 else 0) ≤ δ^2

def Target : Prop :=
  ∀ (n d m k : ℕ) (p : Fin n → ℝ) (P : Cube n → ℝ) (F : Form n) (δ : ℝ),
    1 ≤ d → 0 < k → 0 ≤ δ → (∀ i, 0 < p i ∧ p i < 1) →
    (∀ x, 0 ≤ P x) → Matches p P (2*k) →
    F.size ≤ m → F.depth false ≤ d → LayerBound p k d m δ →
      (∑ x, P x * (F.eval x - approx p k F.eval x)^2) ≤ (2*m*δ)^2 ∧
      |(∑ x, P x * F.eval x) - ∑ x, mass p x * F.eval x| ≤ 2*m*δ

end
end Boundary
