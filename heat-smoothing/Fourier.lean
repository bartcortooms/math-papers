import ExpectedHeat
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! §1. Walsh expansion for Theorem 1, (1)–(3). We prove orthogonality, inversion and Parseval. -/

namespace HeatCube
open Finset
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- §1, Theorem 1. The sign represented by one Boolean coordinate. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- §1, Theorem 1. A repeated coordinate cancels in a product of characters. -/
lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- §1, Theorem 1. Write the character as a product of signs. -/
lemma walsh_eq (S : Finset (Fin n)) (x : Point n) : walsh S x = ∏ i ∈ S, sgn (x i) := rfl

/-- §1, Theorem 1. Extend the product to all coordinates with unit factors. -/
lemma walsh_univ (S : Finset (Fin n)) (x : Point n) :
    walsh S x = ∏ i, if i ∈ S then sgn (x i) else 1 :=
  (Fintype.prod_ite_mem S _).symm

/-- §1, Theorem 1. The constant character is one. -/
lemma walsh_empty (x : Point n) : walsh ∅ x = 1 := by simp [walsh]

/-- §1, Theorem 1. The cube has 2ⁿ points. -/
lemma card_point : (Fintype.card (Point n) : ℝ) = 2 ^ n := by simp [Point]

/-- §1, Theorem 1. The normalizing denominator is positive. -/
lemma card_point_pos : (0 : ℝ) < Fintype.card (Point n) := by rw [card_point]; positivity

/-! ### Linearity and monotonicity of the mean -/

/-- §1, Theorem 1. The fixed finite sum agrees with Mathlib’s uniform expectation. -/
lemma mean_eq_expect (f : Point n → ℝ) : mean f = 𝔼 x, f x :=
  (Fintype.expect_eq_sum_div_card f).symm

/-- §1, Theorem 1. Uniform expectation distributes over addition. -/
lemma mean_add (f g : Point n → ℝ) : mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean_eq_expect]
  exact expect_add_distrib _ _ _

/-- §1, Theorem 1. Uniform expectation distributes over subtraction. -/
lemma mean_sub (f g : Point n → ℝ) : mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean_eq_expect]
  exact expect_sub_distrib _ _ _

/-- §1, Theorem 1. Extract a constant factor on the left. -/
lemma mean_mul_left (c : ℝ) (f : Point n → ℝ) : mean (fun x => c * f x) = c * mean f := by
  simp only [mean_eq_expect]
  exact (mul_expect _ _ _).symm

/-- §1, Theorem 1. Extract a constant factor on the right. -/
lemma mean_mul_right (c : ℝ) (f : Point n → ℝ) : mean (fun x => f x * c) = mean f * c := by
  simp only [mean_eq_expect]
  exact (expect_mul _ _ _).symm

/-- §1, Theorem 1. Uniform expectation fixes constants. -/
lemma mean_const (c : ℝ) : mean (fun _ : Point n => c) = c := by
  simp only [mean_eq_expect]
  exact Fintype.expect_const _

/-- §1, Theorem 1. Exchange expectation with a finite sum of observables. -/
lemma mean_sum {ι : Type*} (s : Finset ι) (F : ι → Point n → ℝ) :
    mean (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, mean (F i) := by
  simp only [mean_eq_expect]
  exact expect_sum_comm univ s (fun x i => F i x)

/-- §1, Theorem 1. Pointwise comparison passes to the mean. -/
lemma mean_le_mean {f g : Point n → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  simp only [mean_eq_expect]
  exact expect_le_expect (fun x _ => h x)

/-- §1, Theorem 1. Expectations of nonnegative functions are nonnegative. -/
lemma mean_nonneg {f : Point n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f := by
  simp only [mean_eq_expect]
  exact expect_nonneg (fun x _ => h x)

/-- §1, Theorem 1. The absolute mean is bounded by the mean absolute value. -/
lemma abs_mean_le (f : Point n → ℝ) : |mean f| ≤ mean (fun x => |f x|) := by
  simp only [mean_eq_expect]
  exact abs_expect_le _ _

/-- §1, Theorem 1. Exchange two independent uniform expectations. -/
lemma mean_comm (F : Point n → Point n → ℝ) :
    mean (fun x => mean fun y => F x y) = mean (fun y => mean fun x => F x y) := by
  simp only [mean_eq_expect]
  exact expect_comm univ univ F

/-- §1, Theorem 1. Cauchy–Schwarz for the pairing in (1). -/
lemma mean_cs (f g : Point n → ℝ) :
    mean (fun x => f x * g x) ^ 2 ≤ mean (fun x => f x ^ 2) * mean (fun x => g x ^ 2) := by
  simp only [mean_eq_expect]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

/-! ### Orthogonality -/

/-- §1, Theorem 1. Factor a product of single-coordinate tests using independence. -/
lemma mean_prod (g : Fin n → Bool → ℝ) :
    mean (fun x : Point n => ∏ i, g i (x i)) = ∏ i, ((g i true + g i false) / 2) := by
  unfold mean
  rw [← Fintype.prod_sum, card_point, prod_div_distrib]
  simp

/-- §1, Theorem 1. Only the empty character has nonzero mean. -/
lemma mean_walsh (S : Finset (Fin n)) : mean (walsh S) = if S = ∅ then 1 else 0 := by
  have h : mean (walsh S) = ∏ i, (((if i ∈ S then sgn true else 1) +
      (if i ∈ S then sgn false else 1)) / 2) :=
    (congrArg mean (funext (walsh_univ S))).trans
      (mean_prod (fun i b => if i ∈ S then sgn b else 1))
  rw [h]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    apply prod_eq_zero (mem_univ i)
    simp [hi, sgn]

/-- §1, Theorem 1. Products of characters correspond to symmetric differences. -/
lemma walsh_mul (S S' : Finset (Fin n)) (x : Point n) :
    walsh S x * walsh S' x = walsh (symmDiff S S') x := by
  rw [walsh_univ, walsh_univ, walsh_univ, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [Finset.mem_symmDiff, h, h', sgn_mul_self]

/-- §1, Theorem 1. Orthogonality in the normalization of (3). -/
lemma walsh_orth (S S' : Finset (Fin n)) :
    mean (fun x => walsh S x * walsh S' x) = if S = S' then 1 else 0 := by
  simp_rw [walsh_mul]
  rw [mean_walsh]
  simp

/-- §1, Theorem 1. The sum over all characters gives the scaled diagonal kernel. -/
lemma walsh_dual (x y : Point n) :
    ∑ S : Finset (Fin n), walsh S x * walsh S y = if x = y then 2 ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), walsh S x * walsh S y = ∏ i ∈ S, sgn (x i) * sgn (y i) := by
    intro S; rw [walsh_eq, walsh_eq, prod_mul_distrib]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst hxy
    simp [sgn_mul_self]
    norm_num
  · have : ∃ i, x i ≠ y i := by
      by_contra hc
      push_neg at hc
      exact hxy (funext hc)
    obtain ⟨i, hi⟩ := this
    apply prod_eq_zero (mem_univ i)
    revert hi
    cases x i <;> cases y i <;> simp [sgn]

/-! ### Inversion and Parseval -/

/-- §1, Theorem 1. Recover the function by summing its Walsh expansion. -/
lemma inversion (f : Point n → ℝ) (x : Point n) :
    f x = ∑ S : Finset (Fin n), coeff f S * walsh S x := by
  have h : ∀ S : Finset (Fin n), coeff f S * walsh S x =
      (∑ y, f y * (walsh S y * walsh S x)) / 2 ^ n := by
    intro S
    unfold coeff mean
    rw [card_point, div_mul_eq_mul_div, sum_mul]
    simp only [mul_assoc]
  simp_rw [h]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, walsh_dual]
  simp

/-- §1, Theorem 1. Parseval in bilinear form, used for (3). -/
lemma parseval (f g : Point n → ℝ) :
    mean (fun x => f x * g x) = ∑ S : Finset (Fin n), coeff f S * coeff g S := by
  have h : (fun x => f x * g x) =
      fun x => ∑ S : Finset (Fin n), coeff g S * (f x * walsh S x) := by
    funext x
    conv_lhs => rw [inversion g x]
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  rw [h, mean_sum]
  apply sum_congr rfl
  intro S _
  rw [mean_mul_left, mul_comm]
  rfl

/-- §1, Theorem 1. Read off a coefficient of a Walsh expansion. -/
lemma coeff_poly (c : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    coeff (fun x => ∑ S : Finset (Fin n), c S * walsh S x) U = c U := by
  unfold coeff
  simp_rw [sum_mul, mul_assoc]
  rw [mean_sum]
  simp_rw [mean_mul_left, walsh_orth]
  simp

/-- §1, Theorem 1. Coefficients respect differences. -/
lemma coeff_sub (f g : Point n → ℝ) (S : Finset (Fin n)) :
    coeff (fun x => f x - g x) S = coeff f S - coeff g S := by
  unfold coeff
  simp_rw [sub_mul]
  exact mean_sub _ _

/-- §1, Theorem 1. Coefficients respect scalar multiplication. -/
lemma coeff_smul (c : ℝ) (f : Point n → ℝ) (S : Finset (Fin n)) :
    coeff (fun x => c * f x) S = c * coeff f S := by
  unfold coeff
  simp_rw [mul_assoc]
  exact mean_mul_left _ _

/-- §1, Theorem 1. The zeroth coefficient is the expectation. -/
lemma coeff_empty (f : Point n → ℝ) : coeff f ∅ = mean f := by
  simp [coeff, walsh_empty]

end
end HeatCube
