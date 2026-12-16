import TwoPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The lower two-point bound

In *Almost linear heat smoothing on the Hamming cube for exponents at least two*,
Section 4 proves the left side of (7), labelled `twopoint`, by Cauchy–Schwarz
on a segment. Here `twopoint_lower` proves the same statement by a different argument.

For `α ≥ β > 0`, put `X = (α/β)^(p/2)` and `lam = 1 - 2/p`. Dividing the desired
inequality by `(αβ)^(p/2)` reduces it to
`cosh(lam * log X) - 1 ≤ lam² * (cosh(log X) - 1)`.
Twice we prove a difference is nonnegative by checking its derivative and its value
at zero. The cases of zero and opposite signs need only algebra.

Section 5 uses the result to pass from the energy estimate (3) to the pairing (1).
The corresponding argument in `Pairing.lean` applies it to noise kernels first.
-/

namespace HeatCube
noncomputable section
open Real

/-- Section 4, auxiliary calculus step for (7). A function with nonnegative
derivative on the positive half-line lies above its value at zero. Apply this
first to the hyperbolic sine difference and then to the hyperbolic cosine difference. -/
lemma mono_of_hasDeriv {F F' : ℝ → ℝ} (h : ∀ z, HasDerivAt F (F' z) z)
    (hpos : ∀ z, 0 < z → 0 ≤ F' z) {z : ℝ} (hz : 0 ≤ z) : F 0 ≤ F z := by
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun z => (h z).continuousAt).continuousOn
    · exact fun z _ => (h z).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(h x).deriv]
      exact hpos x (by simpa using hx)
  exact hm Set.self_mem_Ici hz hz

/-- Section 4, auxiliary estimate for (7). Monotonicity of twice the
hyperbolic cosine on nonnegative arguments gives the derivative sign in `chi_nonneg`. -/
lemma cosh_mono_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    exp a + exp (-a) ≤ exp b + exp (-b) := by
  have hP : 1 ≤ exp a := Real.one_le_exp ha
  have hQ : exp a ≤ exp b := Real.exp_le_exp.mpr hab
  -- The decrease in the reciprocal term cannot exceed the increase in exp.
  rw [Real.exp_neg, Real.exp_neg]
  have h1 : (exp a)⁻¹ - (exp b)⁻¹ = (exp b - exp a) / (exp a * exp b) :=
    inv_sub_inv (Real.exp_pos a).ne' (Real.exp_pos b).ne'
  have denom : 1 ≤ exp a * exp b := by nlinarith
  have h2 : (exp b - exp a) / (exp a * exp b) ≤ exp b - exp a :=
    div_le_self (sub_nonneg.mpr hQ) denom
  linarith

/-- Section 4, auxiliary estimate for (7). The inequality
`sinh(z * lam) ≤ lam * sinh z` for `0 ≤ lam ≤ 1` makes the derivative in
`psi_nonneg` nonnegative. -/
lemma chi_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    exp (z * lam) - exp (-(z * lam)) ≤ lam * (exp z - exp (-z)) := by
  have hd : ∀ z : ℝ, HasDerivAt
      (fun z => lam * (exp z - exp (-z)) - (exp (z * lam) - exp (-(z * lam))))
      (lam * (exp z + exp (-z)) - lam * (exp (z * lam) + exp (-(z * lam)))) z := by
    intro z
    have dExp := Real.hasDerivAt_exp z
    have dNegExp := (hasDerivAt_neg' z).exp
    have dScaled := (hasDerivAt_mul_const lam (x := z)).exp
    have dNegScaled := ((hasDerivAt_mul_const lam (x := z)).fun_neg).exp
    have diff := ((dExp.fun_sub dNegExp).const_mul lam).fun_sub
      (dScaled.fun_sub dNegScaled)
    exact diff.congr_deriv (by ring)
  -- The derivative of the gap is 2 * lam * (cosh z - cosh (z * lam)).
  have hm := mono_of_hasDeriv hd (fun z hz => by
    have hzl : z * lam ≤ z := mul_le_of_le_one_right hz.le h1
    have hcosh := cosh_mono_exp (mul_nonneg hz.le h0) hzl
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hcosh h0)) hz
  simp at hm
  linarith

/-- Section 4, auxiliary estimate for (7). The increment of the hyperbolic
cosine from zero at `z * lam` is at most `lam²` times its increment at `z`. -/
lemma psi_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    exp (z * lam) + exp (-(z * lam)) ≤ lam ^ 2 * (exp z + exp (-z)) + 2 * (1 - lam ^ 2) := by
  have hd : ∀ z : ℝ, HasDerivAt
      (fun z => lam ^ 2 * (exp z + exp (-z)) + 2 * (1 - lam ^ 2) -
        (exp (z * lam) + exp (-(z * lam))))
      (lam * (lam * (exp z - exp (-z)) - (exp (z * lam) - exp (-(z * lam))))) z := by
    intro z
    have dExp := Real.hasDerivAt_exp z
    have dNegExp := (hasDerivAt_neg' z).exp
    have dScaled := (hasDerivAt_mul_const lam (x := z)).exp
    have dNegScaled := ((hasDerivAt_mul_const lam (x := z)).fun_neg).exp
    have main := ((dExp.fun_add dNegExp).const_mul (lam ^ 2)).add_const (2 * (1 - lam ^ 2))
    have diff := main.fun_sub (dScaled.fun_add dNegScaled)
    exact diff.congr_deriv (by ring)
  -- The derivative is lam times the gap just proved nonnegative.
  have hm := mono_of_hasDeriv hd (fun _ hz =>
    mul_nonneg h0 (sub_nonneg.mpr (chi_nonneg h0 h1 hz.le))) hz
  simp at hm
  linarith

/-- Section 4, auxiliary estimate for (7). Substitute `z = log X` in
`psi_nonneg` to express the inequality in terms of a ratio and its reciprocal. -/
lemma rpow_cosh {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {X : ℝ} (hX : 1 ≤ X) :
    X ^ lam + X ^ (-lam) ≤ lam ^ 2 * (X + X⁻¹) + 2 * (1 - lam ^ 2) := by
  have hX0 : 0 < X := by linarith
  have h := psi_nonneg h0 h1 (Real.log_nonneg hX)
  rw [← mul_neg, ← Real.rpow_def_of_pos hX0, ← Real.rpow_def_of_pos hX0, Real.exp_neg,
    Real.exp_log hX0] at h
  exact h

/-- Section 4, left side of (7) for positive inputs in decreasing order.
Apply `rpow_cosh` to the ratio of their half powers, then clear the denominators. -/
lemma lower_pos {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hβ : 0 < β) (hαβ : β ≤ α) :
    (1 - (1 - 2 / p) ^ 2) * (α ^ (p / 2) - β ^ (p / 2)) ^ 2 ≤
      (α - β) * (α ^ (p - 1) - β ^ (p - 1)) := by
  have hα : 0 < α := hβ.trans_le hαβ
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p ≤ 1 := (div_le_one hp0).mpr hp
  have h2p' : 0 < 2 / p := by positivity
  -- Separate the two powers that remain after clearing the denominator.
  have ha' : 0 < α ^ (p / 2 - 1) := Real.rpow_pos_of_pos hα _
  have hb' : 0 < β ^ (p / 2 - 1) := Real.rpow_pos_of_pos hβ _
  have ea : α ^ (p / 2) = α * α ^ (p / 2 - 1) :=
    (mul_rpow_sub_one hα.le (by linarith)).symm
  have eb : β ^ (p / 2) = β * β ^ (p / 2 - 1) :=
    (mul_rpow_sub_one hβ.le (by linarith)).symm
  have ea1 : α ^ (p - 1) = α * α ^ (p / 2 - 1) * α ^ (p / 2 - 1) := by
    rw [← ea, ← Real.rpow_add hα]
    congr 1
    ring
  have eb1 : β ^ (p - 1) = β * β ^ (p / 2 - 1) * β ^ (p / 2 - 1) := by
    rw [← eb, ← Real.rpow_add hβ]
    congr 1
    ring
  -- Set X = (α/β)^(p/2). Its power of order 1 - 2/p is (α/β)^(p/2 - 1).
  have hX : 1 ≤ α ^ (p / 2) / β ^ (p / 2) := by
    rw [one_le_div (Real.rpow_pos_of_pos hβ _)]
    exact Real.rpow_le_rpow hβ.le hαβ (by linarith)
  have ratio_bound := rpow_cosh (lam := 1 - 2 / p)
    (sub_nonneg.mpr h2p) (sub_le_self _ h2p'.le) hX
  have eX : (α ^ (p / 2) / β ^ (p / 2)) ^ (1 - 2 / p) = α ^ (p / 2 - 1) / β ^ (p / 2 - 1) := by
    have e : p / 2 * (1 - 2 / p) = p / 2 - 1 := by field_simp
    rw [Real.div_rpow (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le _),
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le, e]
  rw [Real.rpow_neg (div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le _)), eX,
    ea, eb] at ratio_bound
  rw [ea, eb, ea1, eb1]
  generalize α ^ (p / 2 - 1) = a' at *
  generalize β ^ (p / 2 - 1) = b' at *
  generalize 1 - 2 / p = lam at *
  -- Multiply by (αβ)^(p/2) to recover the mixed and diagonal terms of (7).
  have hpos : 0 < α * a' * (β * b') := by positivity
  have scaled := mul_le_mul_of_nonneg_right ratio_bound hpos.le
  have mixed : (a' / b' + (a' / b')⁻¹) * (α * a' * (β * b')) =
      α * β * (a' ^ 2 + b' ^ 2) := by
    field_simp
  have diagonal : (lam ^ 2 * (α * a' / (β * b') + (α * a' / (β * b'))⁻¹) +
      2 * (1 - lam ^ 2)) * (α * a' * (β * b')) =
      lam ^ 2 * ((α * a') ^ 2 + (β * b') ^ 2) + 2 * (1 - lam ^ 2) * ((α * a') * (β * b')) := by
    field_simp
  rw [mixed, diagonal] at scaled
  nlinarith only [scaled]

/-- Section 4, coefficient in (7). Rewrite `1 - lam²` at `lam = 1 - 2/p` as
the factor `4(p - 1)/p²` used for the pairing in Section 5. -/
lemma c_eq {p : ℝ} (hp : 2 ≤ p) : 1 - (1 - 2 / p) ^ 2 = 4 * (p - 1) / p ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  field_simp
  ring

/-- Section 4, left side of (7) for equal signs. Include a vanishing
magnitude and exchange the arguments to cover both orders. -/
lemma lower_same {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (1 - (1 - 2 / p) ^ 2) * (α ^ (p / 2) - β ^ (p / 2)) ^ 2 ≤
      (α - β) * (α ^ (p - 1) - β ^ (p - 1)) := by
  have ordered : ∀ {α β : ℝ}, 0 ≤ β → β ≤ α →
      (1 - (1 - 2 / p) ^ 2) * (α ^ (p / 2) - β ^ (p / 2)) ^ 2 ≤
        (α - β) * (α ^ (p - 1) - β ^ (p - 1)) := by
    intro α β hβ h
    rcases eq_or_lt_of_le hβ with h0 | h0
    · subst h0
      have hα : 0 ≤ α := h
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero,
        sub_zero, rpow_half_sq hα, mul_rpow_sub_one hα (by linarith)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hα p) (sub_le_self 1 (sq_nonneg _))
    · exact lower_pos hp h0 h
  rcases le_total β α with h | h
  · exact ordered hβ h
  · have reversed := ordered hα h
    nlinarith only [reversed]

/-- Section 4, left side of (7) for opposite signs. The mixed-term
estimate in `same_sign` gives the lower bound with coefficient one for sums. -/
lemma lower_opp {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (1 - (1 - 2 / p) ^ 2) * (α ^ (p / 2) + β ^ (p / 2)) ^ 2 ≤
      (α + β) * (α ^ (p - 1) + β ^ (p - 1)) := by
  have hp0 : p ≠ 0 := by linarith
  have e1 := mul_rpow_sub_one hα hp0
  have e1' := mul_rpow_sub_one hβ hp0
  have e2 := rpow_half_sq hα p
  have e2' := rpow_half_sq hβ p
  -- Changing differences to sums reverses the comparison of the mixed terms.
  have sum_bound : (α ^ (p / 2) + β ^ (p / 2)) ^ 2 ≤
      (α + β) * (α ^ (p - 1) + β ^ (p - 1)) := by
    nlinarith only [e1, e1', e2, e2', same_sign hp hα hβ]
  exact (mul_le_of_le_one_left (sq_nonneg (α ^ (p / 2) + β ^ (p / 2))) (sub_le_self 1 (sq_nonneg _))).trans
    sum_bound

/-- Section 4, left side of (7) (`twopoint`) for arbitrary real inputs.
This is the scalar comparison used in Section 5 to deduce (1) from (3). -/
theorem twopoint_lower {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    4 * (p - 1) / p ^ 2 * (signedPower (p / 2) a - signedPower (p / 2) b) ^ 2 ≤
      (a - b) * (signedPower (p - 1) a - signedPower (p - 1) b) := by
  rw [← c_eq hp]
  have hα := abs_nonneg a
  have hβ := abs_nonneg b
  have hSame := lower_same hp hα hβ
  have hOpposite := lower_opp hp hα hβ
  unfold signedPower
  generalize 1 - (1 - 2 / p) ^ 2 = c at *
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, if_true, if_false]
  · have ea : a = -|a| := by rw [abs_of_neg ha]; ring
    have eb : b = -|b| := by rw [abs_of_neg hb]; ring
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    nlinarith only [hSame]
  · have ea : a = -|a| := by rw [abs_of_neg ha]; ring
    have eb : b = |b| := (abs_of_nonneg (not_lt.mp hb)).symm
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    nlinarith only [hOpposite]
  · have ea : a = |a| := (abs_of_nonneg (not_lt.mp ha)).symm
    have eb : b = -|b| := by rw [abs_of_neg hb]; ring
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    nlinarith only [hOpposite]
  · have ea : a = |a| := (abs_of_nonneg (not_lt.mp ha)).symm
    have eb : b = |b| := (abs_of_nonneg (not_lt.mp hb)).symm
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    nlinarith only [hSame]

end
end HeatCube
