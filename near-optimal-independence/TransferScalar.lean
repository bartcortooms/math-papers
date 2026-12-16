import TransferDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimate for a fixed pair of marked orders, with exact matching. -/
namespace CircuitTransfer

/-- In the two factorials, reserve one copy of a! to absorb the binomial
coefficient. The remaining factors are bounded by a+b. -/
private theorem pair_factorials (J a b : ℕ) :
    (J.choose a : ℝ) * ((a+b).factorial : ℝ)^2 ≤
      ((a+b : ℕ) : ℝ)^(a+2*b) * (J : ℝ)^a := by
  suffices J.choose a * (a+b).factorial^2 ≤ (a+b)^(a+2*b) * J^a by
    exact_mod_cast this
  have fac : a.factorial * (a+b).descFactorial b = (a+b).factorial := by
    simpa only [Nat.add_sub_cancel] using
      Nat.factorial_mul_descFactorial (Nat.le_add_left b a)
  calc
    _ = ((a+b).factorial * (a+b).descFactorial b) * J.descFactorial a := by
      rw [Nat.descFactorial_eq_factorial_mul_choose J a, ← fac]
      ring
    _ ≤ ((a+b)^(a+b) * (a+b)^b) * J^a :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le_pow _)
        (Nat.descFactorial_le_pow _ _)) (Nat.descFactorial_le_pow _ _)
    _ = _ := by rw [← pow_add, show a+b+b = a+2*b by omega]

private theorem pair_bases {w k C H θ : ℝ} (hw : 0 < w) (hk : w ≤ k)
    (hc : 1 ≤ C) (htk : (64*C*H)^2 * w ≤ θ^2 * k) :
    4*(C*w)*(2*k+w)*(2*H/k)^2 ≤ θ^2 ∧ (C*w)^2*(2*H/k)^2 ≤ θ^2 := by
  have kp := hw.trans_le hk
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have scale (A : ℝ) (hA : 4*A ≤ 4096*C^2*w*k) : A*(2*H/k)^2 ≤ θ^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < k^2)).mpr
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg H),
      mul_le_mul_of_nonneg_right htk kp.le]
  constructor
  · apply scale
    have j : 2*k+w ≤ 3*k := by linarith only [hk]
    have c : C ≤ C^2 := by nlinarith only [hc]
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ C*w),
      mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ w*k),
      show 0 ≤ C^2*w*k by positivity]
  · apply scale
    linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ C^2*w),
      show 0 ≤ C^2*w*k by positivity]

private theorem split_powers (X J T : ℝ) (a b : ℕ) :
    X^(a+2*b) * (2^a*T^(a+b))^2 * J^a =
      (4*X*J*T^2)^a * (X^2*T^2)^b := by
  rw [mul_pow _ _ 2, pow_right_comm (2:ℝ) a 2, pow_right_comm T (a+b) 2,
    pow_add (T^2), pow_add X, pow_mul X, show (2:ℝ)^2 = 4 by norm_num]
  simp only [mul_pow]
  ring

/-- The square of the contraction estimate for one pair (a,b) is at
most the square of the geometric majorant, including when a or b is zero. -/
theorem pair_scalar {W k a b : ℕ} {C θ : ℝ} (hw : 1 ≤ W) (hk : W ≤ k)
    (hc : 1 ≤ C) (ht : 0 ≤ θ)
    (htk : (64*C*harm (2*W))^2 * W ≤ θ^2 * k) (hr : 1 ≤ a+b) :
    (C*W / ((a+b : ℕ) : ℝ))^(a+2*b) *
      (((2*k+W).choose a : ℝ) * (diffBound W k a b)^2) ≤ (θ^(a+b))^2 := by
  let X := C*W / ((a+b : ℕ) : ℝ)
  let T := 2 * harm (2*W) / k
  let J := 2*k+W
  have wp : 0 < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have rp : 0 < ((a+b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a+b by omega)
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have xp : 0 ≤ X := div_nonneg (mul_nonneg cp.le wp.le) rp.le
  have cancel : X * ((a+b : ℕ) : ℝ) = C*W := div_mul_cancel₀ _ rp.ne'
  obtain ⟨first, second⟩ := pair_bases wp (show (W : ℝ) ≤ k by exact_mod_cast hk) hc htk
  calc
    _ = X^(a+2*b) * (2^a*T^(a+b))^2 * ((J.choose a : ℝ) * ((a+b).factorial : ℝ)^2) := by
      unfold diffBound X T J
      rw [mul_pow _ _ 2]
      ring
    _ ≤ X^(a+2*b) * (2^a*T^(a+b))^2 * (((a+b : ℕ) : ℝ)^(a+2*b) * (J : ℝ)^a) :=
      mul_le_mul_of_nonneg_left (pair_factorials J a b)
        (mul_nonneg (pow_nonneg xp _) (sq_nonneg _))
    _ = (X * ((a+b : ℕ) : ℝ))^(a+2*b) * (2^a*T^(a+b))^2 * (J : ℝ)^a := by
      rw [mul_pow]
      ring
    _ = (4*(C*W)*(2*k+W)*T^2)^a * ((C*W)^2*T^2)^b := by
      rw [cancel, split_powers, show (J : ℝ) = 2*k+W by unfold J; push_cast; rfl]
    _ ≤ (θ^2)^a * (θ^2)^b := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) first a)
        (pow_le_pow_left₀ (by positivity) second b) (by positivity)
        (pow_nonneg (pow_nonneg ht _) _)
    _ = _ := by rw [← pow_add, pow_right_comm]

#print axioms pair_scalar

end CircuitTransfer
