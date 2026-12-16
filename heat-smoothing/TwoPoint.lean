import ExpectedHeat
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Signed powers and the upper two-point bound

In *Almost linear heat smoothing on the Hamming cube for exponents at least two*,
Section 1 sets `H = M_{p/2}(f)`, where `M_a(v) = sgn(v)|v|^a` for positive exponents.
Section 4 writes the norming function as `Φ(f) = M_b(H)` with `b = 2 - 2/p`.

* `twopoint_upper` proves the right side of (7), labelled `twopoint`. Averaging it
  against a noise kernel gives the first inequality in (8), labelled `near`.
* `signedPower_lip` controls the change from `M_b(H)` to `M_b(g)` in the proof
  of (3), labelled `energy`. Its exponent `s` is the paper's `b`.

The left side of (7) is in `Lower.lean`.
-/

namespace HeatCube
noncomputable section

/-- Section 1, normalization before (3). Squaring a half power recovers the full
power, including when the base vanishes. This also applies to the scale factor in (3). -/
lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- Section 4, auxiliary identity for (7). Combine a factor of the base with its
power of order `p - 1`. The hypothesis `p ≠ 0` allows the base to be zero. -/
lemma mul_rpow_sub_one {x : ℝ} (hx : 0 ≤ x) {p : ℝ} (hp : p ≠ 0) : x * x ^ (p - 1) = x ^ p := by
  rw [← Real.rpow_one_add' hx (by simpa using hp)]
  congr 1
  ring

/-- Section 1, normalization before (3). The pointwise identity `H² = |f|^p`
gives the unit second moment of `H` from the unit p-th moment of `f`. -/
lemma signedPower_sq (p v : ℝ) : signedPower (p / 2) v ^ 2 = |v| ^ p := by
  unfold signedPower
  split_ifs <;> simp [rpow_half_sq (abs_nonneg v)]

/-- Section 4, normalization before (7). Taking absolute values removes the
sign in `Φ(v)`, so its q-th power in absolute value is `|v|^p` for conjugate exponents. -/
lemma abs_signedPower (a v : ℝ) : |signedPower a v| = |v| ^ a := by
  unfold signedPower
  have h : 0 ≤ |v| ^ a := Real.rpow_nonneg (abs_nonneg v) a
  split_ifs <;> simp [abs_of_nonneg h]

/-- Section 4, normalization before (7). The identity `v Φ(v) = |v|^p` gives
the leading term one in (8) after averaging over a normalized function. -/
lemma mul_signedPower {p : ℝ} (hp : p ≠ 0) (v : ℝ) : v * signedPower (p - 1) v = |v| ^ p := by
  unfold signedPower
  split_ifs with h
  · rw [← mul_rpow_sub_one (abs_nonneg v) hp, abs_of_neg h]
    ring
  · rw [← mul_rpow_sub_one (abs_nonneg v) hp, abs_of_nonneg (not_lt.mp h)]

/-- Section 4, identity before (7). Composition multiplies the exponents.
With `a = p/2` and `b = 2 - 2/p`, this identifies `M_b(H)` with `Φ(f)`. -/
lemma signedPower_signedPower (a b : ℝ) (v : ℝ) :
    signedPower b (signedPower a v) = signedPower (a * b) v := by
  have hpos : v ≠ 0 → 0 < |v| ^ a := fun h => Real.rpow_pos_of_pos (abs_pos.mpr h) a
  have hnn : 0 ≤ |v| ^ a := Real.rpow_nonneg (abs_nonneg v) a
  unfold signedPower
  by_cases h : v < 0
  · have h1 : -(|v| ^ a) < 0 := by linarith [hpos h.ne]
    simp only [h, if_true, h1, abs_neg, abs_of_nonneg hnn]
    rw [Real.rpow_mul (abs_nonneg v)]
  · have h1 : ¬ (|v| ^ a < 0) := not_lt.mpr hnn
    simp only [h, if_false, h1, abs_of_nonneg hnn]
    rw [Real.rpow_mul (abs_nonneg v)]

/-- Section 5, homogeneity step for (1). Scaling the input by `c > 0` scales
`M_{p/2}` by `c^(p/2)` and hence the energy in (3) by `c^p`. -/
lemma signedPower_smul {c : ℝ} (hc : 0 < c) (a v : ℝ) :
    signedPower a (c * v) = c ^ a * signedPower a v := by
  unfold signedPower
  have h : c * v < 0 ↔ v < 0 := by
    constructor
    · exact fun h => lt_of_not_ge fun hv => h.not_ge (mul_nonneg hc.le hv)
    · exact mul_neg_of_pos_of_neg hc
  rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg v)]
  by_cases hv : v < 0
  · simp only [h, hv, if_true]; ring
  · simp only [h, hv, if_false]

/-! ### Section 4, upper bound in (7) -/

/-- Section 4, right side of (7) for equal signs. The two mixed products
have sum at least twice their geometric mean, so the factor one suffices here. -/
lemma same_sign {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α - β) * (α ^ (p - 1) - β ^ (p - 1)) ≤ (α ^ (p / 2) - β ^ (p / 2)) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have e1 := mul_rpow_sub_one hα hp0
  have e1' := mul_rpow_sub_one hβ hp0
  have e2 := rpow_half_sq hα p
  have e2' := rpow_half_sq hβ p
  -- Write the mixed terms as X² and Y². Their product of square roots is (αβ)^(p/2).
  have hX : (α ^ ((1 : ℝ) / 2) * β ^ ((p - 1) / 2)) ^ 2 = α * β ^ (p - 1) := by
    rw [mul_pow, rpow_half_sq hα, rpow_half_sq hβ, Real.rpow_one]
  have hY : (β ^ ((1 : ℝ) / 2) * α ^ ((p - 1) / 2)) ^ 2 = β * α ^ (p - 1) := by
    rw [mul_pow, rpow_half_sq hβ, rpow_half_sq hα, Real.rpow_one]
  have hA : α ^ ((1 : ℝ) / 2) * α ^ ((p - 1) / 2) = α ^ (p / 2) := by
    rw [← Real.rpow_add' hα (by linarith)]
    congr 1
    ring
  have hB : β ^ ((1 : ℝ) / 2) * β ^ ((p - 1) / 2) = β ^ (p / 2) := by
    rw [← Real.rpow_add' hβ (by linarith)]
    congr 1
    ring
  have hXY : (α ^ ((1 : ℝ) / 2) * β ^ ((p - 1) / 2)) *
      (β ^ ((1 : ℝ) / 2) * α ^ ((p - 1) / 2)) = α ^ (p / 2) * β ^ (p / 2) := by
    rw [← hA, ← hB]; ring
  have mixed_lower : 2 * (α ^ (p / 2) * β ^ (p / 2)) ≤
      α * β ^ (p - 1) + β * α ^ (p - 1) := by
    nlinarith only [hX, hY, hXY, sq_nonneg (α ^ ((1 : ℝ) / 2) * β ^ ((p - 1) / 2) -
      β ^ ((1 : ℝ) / 2) * α ^ ((p - 1) / 2))]
  nlinarith only [e1, e1', e2, e2', mixed_lower]

/-- Section 4, auxiliary inequality for (7). Monotonicity of the power
makes the product of the two differences nonnegative. At `a = p - 1` this bounds
the mixed terms in the opposite-sign case. -/
lemma rpow_mono_mul {a : ℝ} (ha : 0 ≤ a) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ (α - β) * (α ^ a - β ^ a) := by
  rcases le_total α β with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.rpow_le_rpow hα h ha))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.rpow_le_rpow hβ h ha))

/-- Section 4, right side of (7) for opposite signs. The mixed products sum
to at most `α^p + β^p`, giving the factor two for the square of the sum. -/
lemma opp_sign {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α + β) * (α ^ (p - 1) + β ^ (p - 1)) ≤ 2 * (α ^ (p / 2) + β ^ (p / 2)) ^ 2 := by
  have hp0 : p ≠ 0 := by linarith
  have e1 := mul_rpow_sub_one hα hp0
  have e1' := mul_rpow_sub_one hβ hp0
  have e2 := rpow_half_sq hα p
  have e2' := rpow_half_sq hβ p
  have mixed_upper : α * β ^ (p - 1) + β * α ^ (p - 1) ≤ α ^ p + β ^ p := by
    have hm := rpow_mono_mul (by linarith : (0 : ℝ) ≤ p - 1) hα hβ
    nlinarith only [hm, e1, e1']
  have hpos : 0 ≤ α ^ (p / 2) * β ^ (p / 2) :=
    mul_nonneg (Real.rpow_nonneg hα _) (Real.rpow_nonneg hβ _)
  nlinarith

/-- Section 4, right side of (7) (`twopoint`) for arbitrary real inputs.
This bounds the loss in the pairing with `Φ(f)` by twice the loss for `H` in (8). -/
theorem twopoint_upper {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    (a - b) * (signedPower (p - 1) a - signedPower (p - 1) b) ≤
      2 * (signedPower (p / 2) a - signedPower (p / 2) b) ^ 2 := by
  have hα := abs_nonneg a
  have hβ := abs_nonneg b
  have hSame := same_sign hp hα hβ
  have hOpposite := opp_sign hp hα hβ
  have hSquare := sq_nonneg (|a| ^ (p / 2) - |b| ^ (p / 2))
  unfold signedPower
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, if_true, if_false]
  · have ea : a = -|a| := by rw [abs_of_neg ha]; ring
    have eb : b = -|b| := by rw [abs_of_neg hb]; ring
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    nlinarith only [hSame, hSquare]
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
    nlinarith only [hSame, hSquare]

/-! ### Section 4, the projection error in the proof of (3) -/

/-- Section 4, auxiliary estimate in the proof of (3). For `0 ≤ β ≤ α`,
the tangent to the convex power at `α` bounds its increment from above. -/
lemma tangent {s : ℝ} (hs : 1 ≤ s) {α β : ℝ} (hβ : 0 ≤ β) (h : β ≤ α) :
    α ^ s - β ^ s ≤ s * (α - β) * α ^ (s - 1) := by
  rcases eq_or_lt_of_le (hβ.trans h) with hα | hα
  · have hb : β = 0 := le_antisymm (by linarith) hβ
    subst hb
    rw [← hα]
    simp
  · -- Apply Bernoulli's inequality at β/α, then multiply back by α^s.
    have hb := one_add_mul_self_le_rpow_one_add (s := β / α - 1)
      (by have := div_nonneg hβ hα.le; linarith) hs
    rw [show 1 + (β / α - 1) = β / α by ring, Real.div_rpow hβ hα.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hα s)] at hb
    have e : α ^ s = α ^ (s - 1) * α := by
      rw [Real.rpow_sub_one hα.ne']
      field_simp
    have e2 : (1 + s * (β / α - 1)) * α ^ s = α ^ s + s * (β - α) * α ^ (s - 1) := by
      rw [e]
      field_simp
    linarith

/-- Section 4, proof of (3). For inputs of the same sign, use the tangent at
the larger magnitude and replace the slope factor `s` by its upper bound two. -/
lemma lip_same {s : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |α ^ s - β ^ s| ≤ 2 * |α - β| * (α + β) ^ (s - 1) := by
  have ordered : ∀ {α β : ℝ}, 0 ≤ β → β ≤ α →
      |α ^ s - β ^ s| ≤ 2 * |α - β| * (α + β) ^ (s - 1) := by
    intro α β hβ h
    have hα : 0 ≤ α := hβ.trans h
    have hpow : β ^ s ≤ α ^ s := Real.rpow_le_rpow hβ h (by linarith)
    have hslope : α ^ (s - 1) ≤ (α + β) ^ (s - 1) :=
      Real.rpow_le_rpow hα (le_add_of_nonneg_right hβ) (sub_nonneg.mpr hs)
    rw [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      α ^ s - β ^ s ≤ s * (α - β) * α ^ (s - 1) := tangent hs hβ h
      _ ≤ 2 * (α - β) * (α + β) ^ (s - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hs2 (sub_nonneg.mpr h)) hslope
          (Real.rpow_nonneg hα _) (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  rcases le_total β α with h | h
  · exact ordered hβ h
  · have := ordered hα h
    rwa [abs_sub_comm, abs_sub_comm β α, add_comm] at this

/-- Section 4, proof of (3). Across zero, the distance is the sum of the
magnitudes. Bound each factor of order `s - 1` by the same power of this sum. -/
lemma lip_opp {s : ℝ} (hs : 1 ≤ s) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α ^ s + β ^ s ≤ 2 * (α + β) * (α + β) ^ (s - 1) := by
  have hs0 : s ≠ 0 := by linarith
  have h1 : α ^ (s - 1) ≤ (α + β) ^ (s - 1) := Real.rpow_le_rpow hα (by linarith) (by linarith)
  have h2 : β ^ (s - 1) ≤ (α + β) ^ (s - 1) := Real.rpow_le_rpow hβ (by linarith) (by linarith)
  have h3 : 0 ≤ (α + β) ^ (s - 1) := Real.rpow_nonneg (by linarith) _
  rw [← mul_rpow_sub_one hα hs0, ← mul_rpow_sub_one hβ hs0]
  nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ,
    mul_nonneg (add_nonneg hα hβ) h3]

/-- Section 4, pointwise estimate for the projection error in the proof of (3).
The paper uses the factor `b`. This form uses `2` uniformly for `1 ≤ s ≤ 2`,
which still gives the factor four in the estimate of the pairing error. -/
theorem signedPower_lip {s : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2) (a b : ℝ) :
    |signedPower s a - signedPower s b| ≤ 2 * |a - b| * (|a| + |b|) ^ (s - 1) := by
  have hα := abs_nonneg a
  have hβ := abs_nonneg b
  have hSame := lip_same hs hs2 hα hβ
  have hOpposite := lip_opp hs hα hβ
  unfold signedPower
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, if_true, if_false]
  · have ea : a = -|a| := by rw [abs_of_neg ha]; ring
    have eb : b = -|b| := by rw [abs_of_neg hb]; ring
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    rw [show -α ^ s - -β ^ s = -(α ^ s - β ^ s) by ring, abs_neg,
      show -α - -β = -(α - β) by ring, abs_neg]
    exact hSame
  · have ea : a = -|a| := by rw [abs_of_neg ha]; ring
    have eb : b = |b| := (abs_of_nonneg (not_lt.mp hb)).symm
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    rw [show -α ^ s - b ^ s = -(α ^ s + b ^ s) by ring, abs_neg,
      show -α - b = -(α + b) by ring, abs_neg,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hα s) (Real.rpow_nonneg hβ s)),
      abs_of_nonneg (add_nonneg hα hβ)]
    exact hOpposite
  · have ea : a = |a| := (abs_of_nonneg (not_lt.mp ha)).symm
    have eb : b = -|b| := by rw [abs_of_neg hb]; ring
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    rw [show a ^ s - -β ^ s = a ^ s + β ^ s by ring,
      show a - -β = a + β by ring,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hα s) (Real.rpow_nonneg hβ s)),
      abs_of_nonneg (add_nonneg hα hβ)]
    exact hOpposite
  · have ea : a = |a| := (abs_of_nonneg (not_lt.mp ha)).symm
    have eb : b = |b| := (abs_of_nonneg (not_lt.mp hb)).symm
    generalize |a| = α at *
    generalize |b| = β at *
    subst ea eb
    exact hSame

end
end HeatCube
