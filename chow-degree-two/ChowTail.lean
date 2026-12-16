import ChowTargets
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite Chernoff bound on the sign cube. Tilt by just 1/R,
so the moment cost stays constant regardless of the dimension. -/
namespace Chow
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem mgf (a : ι → ℝ) :
    avg (fun x => Real.exp (lin a x)) ≤ Real.exp (energy a / 2) := by
  have prod_form : (∑ x : Cube ι, Real.exp (lin a x)) =
      ∏ i, ∑ b : Bool, Real.exp (a i * bit b) := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => Real.exp (a i * bit b))]
    simp only [lin, Real.exp_sum]
  have count : (Fintype.card (Cube ι) : ℝ) = ∏ _i : ι, (2:ℝ) := by
    simp [Cube]
  have factor (i : ι) : (∑ b : Bool, Real.exp (a i * bit b)) / 2 = Real.cosh (a i) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [bit,zi]
  unfold avg energy
  rw [prod_form, count, ← prod_div_distrib, Finset.sum_div univ (fun i => (a i)^2), Real.exp_sum]
  simp_rw [factor]
  exact prod_le_prod (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)

private theorem scaled_mgf (a : ι → ℝ) (R : ℝ) (hr : 0 < R) (ha : energy a ≤ R^2) :
    avg (fun x => Real.exp (lin a x / R)) ≤ Real.exp 1 := by
  let c := fun i => a i / R
  have hlin (x : Cube ι) : lin a x / R = lin c x := by
    simp only [lin, c, Finset.sum_div, div_mul_eq_mul_div]
  have henergy : energy c ≤ 1 := by
    simp only [energy,c,div_pow, ← Finset.sum_div]
    exact (div_le_one (pow_pos hr 2)).mpr ha
  simp_rw [hlin]
  exact (mgf c).trans (Real.exp_le_exp.mpr (by linarith))

private theorem two_sides (a : ι → ℝ) (R T : ℝ) (hr : 0 < R) (ha : energy a ≤ R^2) :
    prob (fun x => R*T < |lin a x|) * Real.exp T ≤ Real.exp 2 := by
  let c := fun i => -a i
  have hlin (x : Cube ι) : lin c x = -lin a x := by
    simp only [lin,c,neg_mul,sum_neg_distrib]
  have hc : energy c ≤ R^2 := by simpa only [energy,c,neg_sq] using ha
  have point (x : Cube ι) :
      (if R*T < |lin a x| then (1:ℝ) else 0) * Real.exp T ≤
      Real.exp (lin a x / R) + Real.exp (lin c x / R) := by
    split
    next hx =>
      rw [one_mul,hlin]
      rcases lt_abs.mp hx with h|h
      · exact le_add_of_le_of_nonneg
          (Real.exp_le_exp.mpr ((le_div_iff₀ hr).mpr (by linarith))) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
          (Real.exp_le_exp.mpr ((le_div_iff₀ hr).mpr (by linarith)))
    next =>
      rw [zero_mul]
      exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    _ ≤ avg (fun x => Real.exp (lin a x / R)) + avg (fun x => Real.exp (lin c x / R)) := by
      unfold prob avg
      rw [div_mul_eq_mul_div, sum_mul, ← add_div, ← sum_add_distrib]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => point x)) (Nat.cast_nonneg _)
    _ ≤ Real.exp 1 + Real.exp 1 := add_le_add (scaled_mgf a R hr ha) (scaled_mgf c R hr hc)
    _ = 2 * Real.exp 1 := by ring
    _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num

private theorem scale_cost (L : ℕ) (hl : 1000 ≤ L) :
    Real.exp 2 * (L:ℝ)^(2000*L) ≤ Real.exp ((L:ℝ)^4) := by
  have hL : (1000:ℝ) ≤ L := by exact_mod_cast hl
  have hpos : (0:ℝ) < L := by linarith
  have hs : (1000000:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  have hg : (2000*(L:ℝ)) * Real.log (L:ℝ) ≤ (2000*(L:ℝ)) * (L:ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hpos.le) (by positivity)
  have he : Real.exp ((↑(2000*L : ℕ) : ℝ) * Real.log (L:ℝ)) = (L:ℝ)^(2000*L) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  rw [← he, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hg, hs, mul_le_mul_of_nonneg_right hs (sq_nonneg (L:ℝ))]

theorem tail : Tail := by
  intro ι _ _ a L R hl hr ha
  have hpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((L:ℝ)^4))
  refine (two_sides a R ((L:ℝ)^4) hr ha).trans ?_
  rw [div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ (pow_pos hpos _)).mpr (scale_cost L hl)

#print axioms tail
end
end Chow
