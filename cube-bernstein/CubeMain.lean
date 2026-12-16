import Truncation
import Edges
import Dyadic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two unconditioned statements in ExpectedCube.lean. -/
namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate Filter Topology

theorem energy : EnergyEstimate := by
  intro I _ _ r d f hf
  have ha := compare r f
  have hb := quadratic ((2*r+1)*d) (polarPower r f) (low_polar r d f hf)
  have he : moment 2 (polarPower r f) = moment (4*r+2) f := by
    unfold moment polarPower
    apply sum_congr rfl
    intro x _
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (norm_nonneg _), ← pow_succ,
        ← pow_mul, show (2*r+1)*2 = 4*r+2 by omega]
  rw [he] at hb
  push_cast at hb
  exact ha.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem converge (p d : ℕ) (a : Finset I → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hRd : R * d < 1) :
    Tendsto (fun N => moment p (modified d a R N)) atTop
      (𝓝 (moment p (fun x => ∑ s : Finset I with s.card ≤ d, a s * walsh s x))) := by
  apply tendsto_finset_sum
  intro x _
  refine Tendsto.pow (Tendsto.norm ?_) _
  apply tendsto_finset_sum
  intro s hs
  have hlt : ‖(R : ℂ) * (s.card : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hR, Complex.norm_natCast]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_filter.mp hs).2) hR) hRd
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
  simpa only [sub_zero, one_mul] using
    ((tendsto_const_nhds (x := (1 : ℂ))).sub ht).mul_const (a s * walsh s x)

theorem bernstein : Bernstein := by
  intro I _ _ r d f hf
  obtain ⟨a, ha⟩ := hf
  by_cases hd : d = 0
  · have hl (x : Point I) : lap f x = 0 := by
      rw [funext ha, lap_sum]
      apply sum_eq_zero
      intro s hs
      have hh := (mem_filter.mp hs).2
      rw [show s.card = 0 by omega, Nat.cast_zero, zero_mul]
    simp [moment, hl, hd]
  have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let R : ℝ := (2 * (4 * (2*(r : ℝ)+1) * d))⁻¹
  have hr : 0 < R := by unfold R; positivity
  have hA : 2 * R * (4 * (2*(r : ℝ)+1) * d) = 1 := by
    unfold R
    field_simp
  have hRd : R * d < 1 := by
    have hu : 0 ≤ R * (r:ℝ) * d := by positivity
    linarith only [hu, hA]
  let p := 4*r+2
  have lim : Tendsto (fun n : ℕ => 2^p * moment p (modified d a R (2^n)))
      atTop (𝓝 (2^p * moment p f)) := by
    rw [funext ha]
    exact ((converge p d a R hr.le hRd).comp
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))).const_mul _
  have ine : R^p * moment p (lap f) ≤ 2^p * moment p f := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨ω, hw, hwN, hpr⟩ := dyadic n
    rw [funext ha]
    exact truncate_bound energy r d a R hr.le hA (2^n)
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne') ω hw hwN hpr
  apply le_of_mul_le_mul_left _ (pow_pos hr p)
  refine ine.trans_eq ?_
  have eq : R * (16 * (2*(r : ℝ)+1) * d) = 2 := by linarith only [hA]
  rw [← mul_assoc, ← mul_pow, eq]

#print axioms energy
#print axioms bernstein
end
end CubeBernstein
