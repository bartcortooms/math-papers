import TimeTest

/-!
# Moving the center of the test polynomial

The product extension in `products.md` §2 needs an initial estimate for the
absolute masses in §3, Lemma 3 (`thin`) of `heat.tex`. The polynomial for the
selectors is `a(z) = b(1/4 + 3z/4)`. The original polynomial `b` vanishes
to order at least `d` at zero, but the selector polynomial need not.

Two finite changes of variables and convexity give an initial decay
coefficient `d/9`. This replaces the complex analysis in `products.md` §2.
-/

namespace HeatCube.Affine
open Finset
noncomputable section

/-- Evaluate a polynomial through order `n`, as in §2, equation (5) (`gen`). -/
def eval (n : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range (n+1), c i * x ^ i

/-- Absolute coefficient mass at radius `x`, the polynomial `A_j` in §3, Lemma 3 (`thin`). -/
def mass (n : ℕ) (c : ℕ → ℝ) (x : ℝ) := eval n (fun i => |c i|) x

variable {n d : ℕ}

/-- Auxiliary to §2, equation (5) (`gen`). Pad the expansion of `(y+x)^j`
with zero coefficients so every sum ends at the same degree `n`. -/
lemma binom {j : ℕ} (hj : j ≤ n) (x y : ℝ) :
    ∑ i ∈ range (n+1), ((j.choose i:ℝ) * y^(j-i)) * x^i = (y+x)^j := by
  rw [add_comm y x, add_pow]
  symm
  refine (sum_congr rfl (g := fun i => (j.choose i:ℝ) * y^(j-i) * x^i)
    (fun _ _ => by ring)).trans ?_
  apply sum_subset (range_mono (Nat.succ_le_succ hj))
  intro i _ hi
  simp [Nat.choose_eq_zero_of_lt (show j < i by simp at hi; omega)]

/-- Auxiliary to §3, Lemma 3 (`thin`) for `products.md` §2. If `a(z) = b(y+r*z)`,
the mass of `a` at `w ≥ 0` is bounded by the mass of `b` at `|y| + |r|*w`. -/
lemma translate (a b : ℕ → ℝ) {y r w : ℝ} (hw : 0 ≤ w)
    (h : ∀ z, eval n a z = eval n b (y+r*z)) :
    mass n a w ≤ mass n b (|y|+|r| * w) := by
  -- Contribution of the old monomial of order j to the new coefficient of order i.
  let c (j i : ℕ) := b j * ((j.choose i:ℝ)*y^(j-i)) * r^i
  have coeffIdentity : ∀ z, ∑ i ∈ range (n+1), (a i - ∑ j ∈ range (n+1), c j i)*z^i = 0 := by
    intro z
    simp_rw [sub_mul, sum_mul]
    rw [sum_sub_distrib, sub_eq_zero, sum_comm (f := fun i j => c j i * z^i)]
    refine (h z).trans ?_
    apply sum_congr rfl
    intro j hj
    rw [← binom (Nat.le_of_lt_succ (mem_range.mp hj)), mul_sum]
    exact sum_congr rfl fun i _ => by unfold c; rw [mul_pow]; ring
  -- Compare coefficients by polynomial uniqueness, then regroup by the old order.
  unfold mass eval
  calc
    _ ≤ ∑ i ∈ range (n+1), (∑ j ∈ range (n+1), |c j i|)*w^i := by
      apply sum_le_sum
      intro i hi
      have coeffFormula := sub_eq_zero.mp (pip _ _ coeffIdentity i (mem_range.mp hi))
      simp only [coeffFormula]
      exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hw _)
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← binom (Nat.le_of_lt_succ (mem_range.mp hj)), mul_sum]
      apply sum_congr rfl
      intro i _
      unfold c
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.choose i) : (0:ℝ) ≤ _), abs_pow, abs_pow, mul_pow]
      ring

/-- Product extension of the initial support estimate in §3, Lemma 3 (`thin`).
Use the zero of `b` at the origin to compare the masses of `a` at `1/9` and `1`. -/
lemma atSmall (a b : ℕ → ℝ) (h : ∀ z, eval n a z = eval n b (1/4+3/4*z))
    (ht : ∀ i < d, b i = 0) : mass n a (1/9) ≤ Real.exp (-(d:ℝ)/3) * mass n a 1 := by
  have inverseShift : ∀ z, eval n b z = eval n a (-1/3+4/3*z) := by
    intro z
    rw [h]; congr 1; ring
  -- Transfer the two radii to 1/3 and 1/2 for the original polynomial b.
  have atThird := translate a b (w := 1/9) (by norm_num) h
  have atHalf := translate b a (w := 1/2) (by norm_num) inverseShift
  norm_num at atThird atHalf
  have ratioBound : (2/3:ℝ) ≤ Real.exp (-(1/3)) := by linarith [Real.add_one_le_exp (-(1/3))]
  refine atThird.trans (le_trans ?_ (mul_le_mul_of_nonneg_left atHalf (Real.exp_pos _).le))
  unfold mass eval
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  -- Only orders i ≥ d remain. Each contributes the ratio (2/3)^i.
  by_cases hi : i < d
  · simp [ht i hi]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show (1/3:ℝ) = 2/3*(1/2) by norm_num, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by norm_num) ratioBound i).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith [show (d:ℝ) ≤ i by exact_mod_cast not_lt.mp hi]

/-- Product extension of the initial bound for `A₀(w)` in §3, Lemma 3 (`thin`).
Interpolate between radii `1/9` and `1` to obtain decay `exp (−d*(1-w)/9)`
throughout the unit interval. -/
lemma interpolate (a : ℕ → ℝ)
    (h : mass n a (1/9) ≤ Real.exp (-(d:ℝ)/3) * mass n a 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    mass n a w ≤ Real.exp (-((d:ℝ)/9*(1-w))) * mass n a 1 := by
  let t := (1-w)/3
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : 0 ≤ 1-t := by unfold t; linarith
  have expNegThree : Real.exp (-3) ≤ 1/9 := by
    have h3 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/2:ℝ)) 6
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have radiusBound : w ≤ Real.exp (-3*t) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold t
    linarith
  -- Use convexity on each term before summing against absolute coefficients.
  have termBound : ∀ i : ℕ, Real.exp (d/3*t) * w^i ≤
      t * (Real.exp (d/3)*(1/9)^i) + (1-t) * 1^i := by
    intro i
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw radiusBound i) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, show (d:ℝ)/3*t+i*(-3*t) =
      t • ((d:ℝ)/3+i*(-3:ℝ))+(1-t) • (0:ℝ) by simp only [smul_eq_mul]; ring]
    refine (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht ht' (by ring)).trans ?_
    simp only [smul_eq_mul, Real.exp_zero, one_pow, Real.exp_add, Real.exp_nat_mul]
    gcongr
  -- The factor exp (d/3) will cancel the decay at the smaller radius.
  rw [show (d:ℝ)/9*(1-w) = d/3*t by unfold t; ring, Real.exp_neg, ← div_eq_inv_mul,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  calc
    _ ≤ t*(Real.exp (d/3)*mass n a (1/9))+(1-t)*mass n a 1 := by
      unfold mass eval
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (termBound i) (abs_nonneg (a i)) using 1 <;> ring
    _ ≤ t*(Real.exp (d/3)*(Real.exp (-(d:ℝ)/3)*mass n a 1))+(1-t)*mass n a 1 := by
      gcongr
    _ = _ := by
      rw [← mul_assoc (Real.exp _), ← Real.exp_add, show (d:ℝ)/3 + -↑d/3 = 0 by ring, Real.exp_zero]
      ring

end
end HeatCube.Affine
