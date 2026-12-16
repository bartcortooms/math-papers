import Final

/-!
# Choice of the thinning depth and projection degree on products

This is the arithmetic step in the product counterpart of `heat.tex` §4,
proof of (3) (`energy`). The finite binomial argument in `AffineMass` and
the scaled Young estimate in `ReplicaGap` give different intermediate
constants from `products.md` §3. They yield the same final factor `2⁻¹⁸`.
-/

namespace HeatCube.Replicas
noncomputable section

/-- Product version of the contradiction in §4, proof of (3) (`energy`).
If the normalized energy is too small, choose `J` and `k` so that the product
bound corresponding to §3 (6) (`decay`), the noise cost and the projection
error together fall below the `15/16` required by `testLower`. For `d < 8`
the choice `J = k = 0` suffices. -/
lemma chooseParams {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : E < d / (262144*((Nat.log 2 d : ℝ)+1)^2)) :
    ∃ J k : ℕ, Real.exp ((8*k*((J:ℝ)+1) - d/9/((J:ℝ)+1))/2^J) +
      2*((1:ℝ)/2)^J*E + 128*(E/((k:ℝ)+1)) < 15/16 := by
  by_cases small : d < 8
  · refine ⟨0,0,?_⟩
    have hSmallEnergy : E < 8/262144 := by
      have hScaled := (lt_div_iff₀ (by positivity)).mp hE
      have hSmallDegree : (d:ℝ) < 8 := by exact_mod_cast small
      by_cases hNonneg : 0 ≤ E
      · have hLogSq : (1:ℝ) ≤ ((Nat.log 2 d:ℝ)+1)^2 := one_le_pow₀ (by simp)
        nlinarith [mul_le_mul_of_nonneg_left hLogSq hNonneg]
      · linarith
    have hDegreePos : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hSmallDecay : Real.exp (-((d:ℝ)/9)) ≤ 9/10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp ((d:ℝ)/9)]
    norm_num
    linarith
  -- Select the dyadic scale using the cube parameter lemma at floor(d / 8).
  obtain ⟨J, hDepthLower, hDepthUpper, hDepthLog⟩ := params (d/8) (by omega)
  have hScaleLower : 8 * 2^J * (J+1) ≤ d := by
    rw [mul_assoc]; omega
  have hScaleUpper : d < 32 * 2^J * (J+1) := by
    rw [mul_assoc]; rw [mul_assoc] at hDepthUpper; omega
  have hScaleLog : J ≤ Nat.log 2 d := hDepthLog.trans (Nat.log_mono_right (Nat.div_le_self _ _))
  have hm : (1:ℝ) ≤ (J:ℝ)+1 := by simp
  have hm0 : 0 < (J:ℝ)+1 := by positivity
  have h2J : (0:ℝ) < 2 ^ J := by positivity
  have hScaleLowerR : 8*(2:ℝ)^J * ((J:ℝ)+1) ≤ d := by exact_mod_cast hScaleLower
  have hScaleUpperR : (d:ℝ) < 32*2^J * ((J:ℝ)+1) := by exact_mod_cast hScaleUpper
  have hScaleLogR : (J:ℝ)+1 ≤ (Nat.log 2 d:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hScaleLog
  -- Replace the logarithm in the assumed energy bound by J + 1.
  have hEnergy : E * (262144 * ((J:ℝ)+1)^2) < d := by
    rw [← lt_div_iff₀ (by positivity)]
    exact hE.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le hScaleLogR 2) (by norm_num)))
  -- Choose k = floor(d / (192 (J + 1)²)). Keep both sides of the rounding bound.
  have hFloor := Nat.cast_div_le (α := ℝ) (m := d) (n := 192 * (J+1) * (J+1))
  have hNext : d < (d / (192 * (J+1) * (J+1)) + 1) * (192 * (J+1) * (J+1)) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  generalize d / (192 * (J+1) * (J+1)) = k at hFloor hNext
  refine ⟨J,k,?_⟩
  push_cast at hFloor
  have hNextR : (d:ℝ) < ((k:ℝ)+1) * (192*((J:ℝ)+1)*((J:ℝ)+1)) := by exact_mod_cast hNext
  -- The upper bound on d controls the noise cost.
  have hNoise : 2*((1:ℝ)/2)^J*E < 1/4096 := by
    have hDepthSq : ((J:ℝ)+1) ≤ ((J:ℝ)+1)^2 := by nlinarith
    have hEnergyDyadic : E < 2^J/8192 := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 262144*((J:ℝ)+1)^2 by positivity)
      nlinarith only [hEnergy, hScaleUpperR, mul_le_mul_of_nonneg_left hDepthSq h2J.le]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, div_lt_iff₀ h2J]
    linarith
  -- The next integer above k bounds the discarded mass.
  have hProjection : E / ((k:ℝ)+1) < 192 / 262144 := by
    rw [div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 262144*((J:ℝ)+1)^2 by positivity)
    linarith only [hEnergy, hNextR]
  -- The lower bound on d and the upper bound on k force exponential decay.
  have hDecay : (8*k*((J:ℝ)+1) - d/9/((J:ℝ)+1))/2^J ≤ -(1/2) := by
    rw [div_le_iff₀ h2J, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hm0]
    rw [le_div_iff₀ (by positivity)] at hFloor
    linarith only [hScaleLowerR, hFloor, Nat.cast_nonneg (α := ℝ) d]
  linarith only [hNoise, hProjection, (Real.exp_le_exp.mpr hDecay).trans exp_neg_half]
end
end HeatCube.Replicas
