import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! The finite Bessel calculation from SharpSpan.lean, reproduced here
so this proof can be checked using mathlib alone. -/
namespace DLBessel
open Finset
variable {X I : Type} [Fintype X] [Fintype I]

def pair (p f g : X → ℝ) : ℝ := ∑ x, p x * (f x * g x)

def expand (z : I → X → ℝ) (a : I → ℝ) (x : X) : ℝ :=
  ∑ i, a i * z i x

theorem pair_expand (p f : X → ℝ) (z : I → X → ℝ) (a : I → ℝ) :
    pair p f (expand z a) = ∑ i, a i * pair p f (z i) := by
  simp only [pair, expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

variable [DecidableEq I]

/-- Exact orthogonal second moment, allowing unequal variances and a constant. -/
theorem moment (p : X → ℝ) (z : I → X → ℝ) (v a : I → ℝ)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v i else 0) :
    pair p (expand z a) (expand z a) = ∑ i, v i * (a i)^2 := by
  rw [pair_expand]
  apply sum_congr rfl
  intro i _
  have hs : pair p (expand z a) (z i) = pair p (z i) (expand z a) := by
    unfold pair
    apply sum_congr rfl
    intro x _
    rw [mul_comm (expand z a x)]
  rw [hs, pair_expand]
  simp [gram]
  ring

/-- Bessel's inequality in a homogeneous level, without dividing by the variance. -/
theorem bessel (p g : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : I → X → ℝ) (v : ℝ) (hv : 0 < v)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v else 0) :
    (∑ i, pair p g (z i) ^ 2) ≤ v * pair p g g := by
  let a := fun i => pair p g (z i)
  let f := expand z a
  have he : pair p f f = v * (∑ i, a i ^ 2) := by
    rw [mul_sum]
    exact moment p z (fun _ => v) a gram
  have hd : pair p g f = ∑ i, a i ^ 2 := by
    simp only [f, pair_expand, a, sq]
  have hc : 0 ≤ v^2 * pair p g g - 2*v * pair p g f + pair p f f := by
    unfold pair
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    convert mul_nonneg (hp x) (sq_nonneg (v * g x - f x)) using 1
    ring
  rw [hd, he] at hc
  change (∑ i, a i ^ 2) ≤ _
  apply le_of_mul_le_mul_left _ hv
  linarith only [hc]

end DLBessel
