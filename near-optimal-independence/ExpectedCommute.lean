import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-! Public statements of the two finite shift identities. No library
outside mathlib is imported. The cutoff is defined on all integers, so
differences that cross degree zero are ordinary two-sided differences. -/

namespace PathShift
open Finset
noncomputable section

/-- The order-n difference with step h, evaluated at j. -/
def diff (h : ℤ) (φ : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => φ j
  | n+1, j => diff h φ n (j+h) - diff h φ n j

def mixed (φ : ℤ → ℝ) (a b : ℕ) : ℤ → ℝ :=
  diff (-2) (diff 1 φ b) a

/-- Multiplication of two Walsh characters toggles the coordinates
in exactly one of their two supports. -/
def Scalar : Prop :=
  ∀ {α : Type} [DecidableEq α] (φ : ℤ → ℝ) (S U : Finset α),
    φ ((S ∪ U) \ (S ∩ U)).card =
      ∑ A ∈ (S ∩ U).powerset, ∑ b ∈ range (U.card + 1),
        (U.card.choose b : ℝ) * mixed φ A.card b S.card

/-- At one input, take x U to be the Fourier coefficient of the
degree-W approximant on U times the character indexed by U. -/
def marked {α : Type} [Fintype α] [DecidableEq α]
    (x : Finset α → ℝ) (A : Finset α) (b : ℕ) : ℝ :=
  ∑ U : Finset α, if A ⊆ U then x U * (U.card.choose b : ℝ) else 0

/-- For arbitrary signed arrays x, y, subtracting the unshifted
projection removes exactly the term A empty, b zero. The surviving
terms separate the x- and y-coefficients. -/
def Grouped : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (φ : ℤ → ℝ) (W : ℕ)
    (x y : Finset α → ℝ), (∀ U, W < U.card → x U = 0) →
    (∑ S : Finset α, y S * ∑ U : Finset α, x U *
        (φ ((S ∪ U) \ (S ∩ U)).card - φ S.card)) =
      ∑ A : Finset α, ∑ b ∈ range (W + 1), marked x A b *
        ∑ S : Finset α, if A ⊆ S ∧ 0 < A.card + b then
          y S * mixed φ A.card b S.card else 0

end
end PathShift
