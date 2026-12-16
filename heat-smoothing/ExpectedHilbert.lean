import ExpectedHeat
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Any real inner product space, including the underlying real space of a
complex Hilbert space. No completeness or dimension constraint is needed. -/
namespace HeatCube
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vCoeff (f : Point n → E) (S : Finset (Fin n)) : E :=
  (Fintype.card (Point n) : ℝ)⁻¹ • ∑ x, walsh S x • f x

def vTail (d : ℕ) (f : Point n → E) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → vCoeff f S = 0

def vHeat (t : ℝ) (f : Point n → E) (x : Point n) : E :=
  ∑ S : Finset (Fin n), (Real.exp (-t * S.card) * walsh S x) • vCoeff f S

def vGenerator (f : Point n → E) (x : Point n) : E :=
  ∑ S : Finset (Fin n), ((S.card : ℝ) * walsh S x) • vCoeff f S

def vMoment (p : ℝ) (f : Point n → E) : ℝ :=
  mean fun x => ‖f x‖ ^ p

def HilbertHeatBound : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n d : ℕ) (p t : ℝ) (f : Point n → H), 1 ≤ d → 2 ≤ p → 0 ≤ t → vTail d f →
    vMoment p (vHeat t f) ≤ Real.exp (-(4 * (p-1) / p) * rate d * t) * vMoment p f

def HilbertGeneratorBound : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n d : ℕ) (p : ℝ) (f : Point n → H), 1 ≤ d → 2 ≤ p → vTail d f →
    (4 * (p-1) / p^2 * rate d) * vMoment p f ^ (1 / p) ≤
      vMoment p (vGenerator f) ^ (1 / p)
end
end HeatCube
