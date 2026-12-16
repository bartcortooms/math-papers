import FormulaGap

/-!
Allow up to t/8 comparison rounds. Each pair of rounds shrinks the
active leaf count by a factor at most 4/9, enough to offset one bit
of the initial formula size. All divisions of natural numbers round down.
-/
namespace SharpSpan.Dyadic

theorem balance_budget {t n : ℕ} (size : n ≤ 2^(t/16)) :
    n * 2^(t/8) ≤ 3^(t/8) := by
  let r := t/8 - 2*(t/16)
  have split : t/8 = 2*(t/16)+r := by unfold r; omega
  rw [split, pow_add, pow_add, ← mul_assoc, pow_mul, pow_mul]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by decide) _)
  apply (Nat.mul_le_mul_right _ size).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem final_error {t : ℕ} (ht : 16 ≤ t) :
    (1/2:ℝ)^(16*t) + 2 * 16^(t/8) * (1/2:ℝ)^t ≤ (1/2:ℝ)^(t/4) := by
  have first : (1/2:ℝ)^(16*t) ≤ (1/2:ℝ)^(t/4+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have second : 2 * 16^(t/8) * (1/2:ℝ)^t ≤ (1/2:ℝ)^(t/4+1) := by
    rw [div_pow, one_pow, div_pow, one_pow, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (add_le_add first second).trans_eq (by rw [pow_succ]; ring)

theorem small_error {t : ℕ} (ht : 16 ≤ t) : (1/2:ℝ)^(16*t) < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem nontrivial {t : ℕ} (ht : 16 ≤ t) : (1/2:ℝ)^(t/4) < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

#print axioms balance_budget
#print axioms final_error

end SharpSpan.Dyadic
