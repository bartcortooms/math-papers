import ExpectedThinning
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the binomial thinning estimate

Section 3, Lemma 3 (`thin`) of the heat-smoothing paper. The paper iterates a
sequence of weights backwards from zero. Here `weighted` proves a bound for all
weights by induction forwards in the row index. One step replaces `w` by
`((1+w)/2)^2` in the preceding row. The theorem `thinning` takes `w = 0`.
-/

namespace HeatThinning
open Finset
noncomputable section
variable {n d J : ℕ} {B : ℝ} {ν : ℕ → ℕ → ℝ}

/-- Section 3, Lemma 3 (`thin`), auxiliary sign check. For `w ≥ 0` the sum
`A_j(w)` is nonnegative, so squaring preserves comparisons of such sums. -/
private lemma mass_nonneg (n : ℕ) (ν : ℕ → ℕ → ℝ) (j : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ M n ν j w :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw _)

/-- Section 3, Lemma 3 (`thin`), auxiliary binomial identity. Extend the sum
in Mathlib's `add_pow` through level `n` so that all rows have the same indices. -/
private lemma binomial {l : ℕ} (hl : l ≤ n) (w : ℝ) :
    (∑ i ∈ range (n+1), w ^ i * (l.choose i : ℝ)) = (1+w)^l := by
  rw [add_comm (1 : ℝ), add_pow]
  simp only [one_pow, mul_one]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hl))
  intro i _ hi
  have hli : l + 1 ≤ i := not_lt.mp (mt mem_range.mpr hi)
  simp [Nat.choose_eq_zero_of_lt hli]

/-- Section 3, Lemma 3 (`thin`), first inequality. Take absolute values before
summing the contributions to each new level. The binomial generating function
then evaluates the bound at the midpoint `(1+w)/2`. -/
private lemma halve (h : Data n d J B ν) {j : ℕ} (hj : j < J) {w : ℝ} (hw : 0 ≤ w) :
    M n ν (j+1) w ≤ M n ν j ((1+w)/2) := by
  calc
    M n ν (j+1) w ≤
        ∑ i ∈ range (n+1), ∑ l ∈ range (n+1),
          (|ν j l| / 2^l) * (w^i * (l.choose i : ℝ)) := by
      apply sum_le_sum
      intro i hi
      rw [h.step j hj i (mem_range_succ_iff.mp hi)]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hw i)).trans ?_
      rw [sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro l _
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l.choose i : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^l)]
      ring
    _ = M n ν j ((1+w)/2) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      rw [← mul_sum, binomial (mem_range_succ_iff.mp hl), div_pow]
      ring

/-- Section 3, Lemma 3 (`thin`), Cauchy–Schwarz step. Use the absolute masses
as weights to bound `A_j(x)^2` by `A_j(1) A_j(x^2)`. -/
private lemma cauchy (n : ℕ) (ν : ℕ → ℕ → ℝ) (j : ℕ) (x : ℝ) :
    M n ν j x ^ 2 ≤ M n ν j 1 * M n ν j (x^2) := by
  unfold M
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro l _
    positivity
  · intro l _
    positivity
  · intro l _
    rw [one_pow, mul_one, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm l 2]
    ring

/-- Section 3, Lemma 3 (`thin`), base case. Support on levels at least `d`
gives `A_0(w) ≤ w^d A_0(1)`. The exponential bound uses `w ≤ exp(w-1)`. -/
private lemma initial (h : Data n d J B ν) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    M n ν 0 w ≤ Real.exp (B - d * (1-w)) := by
  have initialTotal : M n ν 0 1 ≤ Real.exp B := by
    simpa using h.total 0 (Nat.zero_le J)
  have hwexp : w ≤ Real.exp (w-1) := by
    simpa using Real.add_one_le_exp (w-1)
  calc
    M n ν 0 w ≤ M n ν 0 1 * w^d := by
      unfold M
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rcases lt_or_ge i d with hi | hi
      · simp [h.tail i hi]
      · rw [one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw hw' hi) (abs_nonneg _)
    _ ≤ Real.exp B * Real.exp (w-1)^d :=
      mul_le_mul initialTotal (pow_le_pow_left₀ hw hwexp d) (pow_nonneg hw d) (Real.exp_pos _).le
    _ = Real.exp (B - d * (1-w)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Section 3, Lemma 3 (`thin`), reciprocal estimate. For `u = 1-w` and
`v = 1-((1+w)/2)^2` the inequality `v(1+u) ≥ u` controls the loss of decay.
Clearing denominators also covers `w = 1`, where `u = v = 0`. -/
private lemma decay (j : ℕ) (d : ℝ) (hd : 0 ≤ d) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    d * (1-w) / (1 + ((j : ℝ)+1) * (1-w)) ≤
      d * (1-((1+w)/2)^2) / (1 + j * (1-((1+w)/2)^2)) := by
  have gapNonneg : 0 ≤ 1-w := sub_nonneg.mpr hw'
  have nextGapNonneg : 0 ≤ 1-((1+w)/2)^2 := by
    have hx : (1+w)/2 ≤ 1 := by linarith
    exact sub_nonneg.mpr ((sq_le (by positivity) hx).trans hx)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  have gapIdentity : d * (1-((1+w)/2)^2) * (1 + ((j : ℝ)+1) * (1-w)) -
      d * (1-w) * (1 + j * (1-((1+w)/2)^2)) = d * (1-w)^2 * (2+w) / 4 := by ring
  rw [gapIdentity]
  positivity

/-- Extension of §3, Lemma 3 (`thin`) to initial decay `D ≥ 0` in place of
a lower support bound. After `j` halvings the exponent retains the term
`−D*(1-w)/(1+j*(1-w))` inside the factor `2⁻ʲ`. -/
lemma propagate {D : ℝ} (hd : 0 ≤ D) (h : Data n d J B ν)
    (hi : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → M n ν 0 w ≤ Real.exp (B - D * (1-w)))
    (j : ℕ) : j ≤ J → ∀ w : ℝ, 0 ≤ w → w ≤ 1 → M n ν j w ≤ Real.exp
      ((B * ((j:ℝ)+1) - D * (1-w) / (1+j*(1-w))) / 2^j) := by
  induction j with
  | zero =>
    intro _ w hw hw'
    simpa using hi w hw hw'
  | succ j ih =>
    intro hj w hw hw'
    have hx : (1+w)/2 ≤ 1 := by linarith
    have hx' : ((1+w)/2)^2 ≤ 1 := (sq_le (by positivity) hx).trans hx
    have hj' : j ≤ J := (Nat.le_succ j).trans hj
    -- The one-step inequality for A_{j+1}(w)^2 in the paper.
    have midpoint : 0 ≤ (1+w)/2 := by positivity
    have step : M n ν (j+1) w ^ 2 ≤ M n ν j 1 * M n ν j (((1+w)/2)^2) := by
      have half := halve h hj hw
      have halfSq := (sq_le_sq₀ (mass_nonneg n ν (j+1) hw)
        (mass_nonneg n ν j midpoint)).mpr half
      exact halfSq.trans (cauchy n ν j ((1+w)/2))
    -- Bound the two factors separately at weights 1 and ((1+w)/2)^2.
    have previous := ih hj' _ (sq_nonneg _) hx'
    have productBound := mul_le_mul (h.total j hj') previous
      (mass_nonneg n ν j (sq_nonneg ((1+w)/2))) (Real.exp_pos _).le
    apply (sq_le_sq₀ (mass_nonneg _ _ _ hw) (Real.exp_pos _).le).mp
    refine (step.trans productBound).trans ?_
    -- Compare the exponents using the reciprocal estimate.
    rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add, Real.exp_le_exp,
      Nat.cast_succ, pow_succ (2 : ℝ) j]
    calc
      _ ≤ B / 2^j + (B * ((j : ℝ) + 1) -
          D * (1-w) / (1 + ((j : ℝ)+1) * (1-w))) / 2^j := by
        exact add_le_add_right
          (div_le_div_of_nonneg_right (sub_le_sub_left (decay j D hd hw hw') _) (by positivity)) _
      _ = _ := by ring

/-- Section 3, strengthened form of Lemma 3 (`thin`). Each step adds `B`
to the numerator of the exponent and increases the denominator in the decay
term by `1-w`. The outside factor `2^(-j)` comes from taking square roots. -/
theorem weighted : Weighted := by
  intro n d J B ν h
  exact propagate (D := d) (by positivity) h (fun _ hw hw' => initial h hw hw')

/-- Section 3, Lemma 3. Evaluation at zero extracts the absolute constant coefficient. -/
lemma mass_zero (n : ℕ) (ν : ℕ → ℕ → ℝ) (j : ℕ) : M n ν j 0 = |ν j 0| := by
  simp [M, sum_range_succ']

/-- Section 3, Lemma 3 (`thin`). Evaluating the weighted estimate at zero
selects the absolute constant coefficient of the last row. -/
theorem thinning : Thinning := by
  intro n d J B ν h
  have H := weighted n d J B ν h J le_rfl 0 le_rfl zero_le_one
  rw [mass_zero] at H
  simpa [add_comm] using H

#print axioms weighted
#print axioms thinning

end
end HeatThinning
