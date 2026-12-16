import SharpBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete Gaussian tilts for the simultaneous bound. We only need the
finitely many integers obtained by rounding the half-scores on the cube.
The one-coordinate normalizing sum is bounded by a geometric series. -/
namespace Chow.Sharp.Proj
noncomputable section
open Finset
open scoped Classical

private def code (z : ℤ) := if 0 ≤ z then (2*z).toNat else (-2*z-1).toNat

private lemma code_inj : Function.Injective code := by
  intro z w h
  unfold code at h
  split_ifs at h <;> omega

private lemma tilt_cost (z : ℤ) :
    Real.exp (-(z:ℝ)^2 / 2) ≤ (4/5:ℝ)^(code z) := by
  have hc : (code z : ℤ) ≤ 2*z^2 := by
    rcases lt_trichotomy z 0 with hz|rfl|hz
    · have h : (code z : ℤ) = -2*z-1 := by unfold code; split <;> omega
      nlinarith
    · simp [code]
    · have h : (code z : ℤ) = 2*z := by unfold code; split <;> omega
      nlinarith [show 1 ≤ z by omega]
  have hc' : (code z : ℝ) ≤ 2*(z:ℝ)^2 := by exact_mod_cast hc
  have he : Real.exp (-(1/4:ℝ)) ≤ 4/5 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (1/4)]
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le he (code z))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

private lemma normalizer (K : Finset ℤ) :
    (∑ z : ↥K, Real.exp (-(z.val:ℝ)^2 / 2)) ≤ 5 := by
  let f := fun z : ↥K => code z.val
  have hf : Function.Injective f := code_inj.comp Subtype.val_injective
  have hr : (0:ℝ) ≤ 4/5 := by norm_num
  have hr' : (4/5:ℝ) < 1 := by norm_num
  calc
    _ ≤ ∑ z : ↥K, (4/5:ℝ)^(f z) := sum_le_sum fun z _ => tilt_cost z.val
    _ = ∑ n ∈ univ.image f, (4/5:ℝ)^n := (sum_image hf.injOn).symm
    _ ≤ ∑' n : ℕ, (4/5:ℝ)^n :=
      (summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun _ _ => by positivity)
    _ = 5 := by rw [tsum_geometric_of_lt_one hr hr']; norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem mgf (a : ι → ℝ) :
    avg (fun x => Real.exp (lin a x)) ≤ Real.exp (energy a / 2) := by
  have prod_form : (∑ x : Cube ι, Real.exp (lin a x)) =
      ∏ i, ∑ b : Bool, Real.exp (a i * bit b) := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => Real.exp (a i * bit b))]
    simp only [lin, Real.exp_sum]
  have count : (Fintype.card (Cube ι) : ℝ) = ∏ _i : ι, (2:ℝ) := by simp [Cube]
  have factor (i : ι) : (∑ b : Bool, Real.exp (a i * bit b)) / 2 = Real.cosh (a i) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [bit,zi]
  unfold avg energy
  rw [prod_form, count, ← prod_div_distrib, Finset.sum_div univ (fun i => (a i)^2), Real.exp_sum]
  simp_rw [factor]
  exact prod_le_prod (fun i _ => (Real.cosh_pos _).le) (fun i _ => Real.cosh_le_exp_half_sq _)

private def score (y t : Row d) : ℝ := (∑ j, t j * y j) - energy t

private lemma rounding (y : Row d) :
    energy y / 4 - d ≤ score y (fun j => (⌊y j / 2⌋ : ℝ)) := by
  have point (u : ℝ) : u^2 / 4 - 1 ≤ (⌊u/2⌋ : ℝ) * u - (⌊u/2⌋ : ℝ)^2 := by
    have hu := Int.floor_le (u/2)
    have hu' := Int.lt_floor_add_one (u/2)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'.le)]
  have hs := sum_le_sum (s := univ) (fun i _ => point (y i))
  simpa only [score, energy, sum_sub_distrib, ← sum_div, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using hs

private lemma tilt_sum (Y : Cube ι → Row d)
    (hY : ∀ t : Row d, avg (fun x => Real.exp (∑ j, t j * Y x j)) ≤ Real.exp (energy t / 2))
    (K : Finset ℤ) :
    (∑ t : Fin d → ↥K, avg (fun x => Real.exp (score (Y x) (fun j => ((t j).val:ℝ))))) ≤
      (5:ℝ)^d := by
  have tilt (t : Row d) :
      avg (fun x => Real.exp (score (Y x) t)) ≤ ∏ j, Real.exp (-(t j)^2 / 2) := by
    calc
      _ = avg (fun x => Real.exp (∑ j, t j * Y x j)) * Real.exp (-energy t) := by
        simp only [avg, score, sub_eq_add_neg, Real.exp_add, ← sum_mul, div_mul_eq_mul_div]
      _ ≤ Real.exp (energy t / 2) * Real.exp (-energy t) :=
        mul_le_mul_of_nonneg_right (hY t) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_sum, ← sum_div, sum_neg_distrib, energy]
        congr 1
        ring
  calc
    _ ≤ ∑ t : Fin d → ↥K, ∏ j, Real.exp (-((t j).val:ℝ)^2 / 2) :=
      sum_le_sum fun t _ => tilt (fun j => ((t j).val:ℝ))
    _ = ∏ _j : Fin d, ∑ z : ↥K, Real.exp (-(z.val:ℝ)^2 / 2) :=
      (Fintype.prod_sum (κ := fun _ : Fin d => ↥K)
        (fun _ z => Real.exp (-(z.val:ℝ)^2 / 2))).symm
    _ ≤ ∏ _j : Fin d, (5:ℝ) :=
      prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun _ _ => normalizer K)
    _ = _ := by simp

private lemma ratio (L : ℕ) (hl : 1000 ≤ L) (hd : d ≤ L) :
    (5:ℝ)^d ≤ err L / 4 * Real.exp (8 * L) := by
  have he : (2:ℝ)^(8*L) ≤ Real.exp (8 * L) := by
    have hh : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    refine le_trans (pow_le_pow_left₀ (by norm_num) hh (8*L)) ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_one]
  rw [err, div_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2:ℝ)^3)^d * ((2:ℝ)^L * (2:ℝ)^2) := by
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by norm_num) (by positivity) (by positivity)
    _ ≤ (2:ℝ)^(8*L) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := he

theorem tail (L : ℕ) (hl : 1000 ≤ L) (hd : d ≤ L) (Y : Cube ι → Row d)
    (hY : ∀ t : Row d, avg (fun x => Real.exp (∑ j, t j * Y x j)) ≤ Real.exp (energy t / 2))
    (bad : Cube ι → Prop) (hbad : ∀ x, bad x → 1024 * (L:ℝ) < energy (Y x)) :
    prob bad ≤ err L / 4 := by
  let K := (univ : Finset (Cube ι × Fin d)).image (fun p => ⌊Y p.1 p.2 / 2⌋)
  let F := fun (x : Cube ι) (t : Fin d → ↥K) =>
    Real.exp (score (Y x) (fun j => ((t j).val:ℝ)))
  have point (x) : (if bad x then (1:ℝ) else 0) * Real.exp (8 * (L:ℝ)) ≤ ∑ t, F x t := by
    split
    next hx =>
      let t : Fin d → ↥K := fun j => ⟨⌊Y x j / 2⌋,
        mem_image.mpr ⟨(x,j), mem_univ _, rfl⟩⟩
      rw [one_mul]
      refine le_trans (b := F x t) ?_
        (single_le_sum (f := F x) (fun _ _ => (Real.exp_pos _).le) (mem_univ t))
      apply Real.exp_le_exp.mpr
      refine le_trans ?_ (rounding (Y x))
      have hd' : (d:ℝ) ≤ L := by exact_mod_cast hd
      linarith [hbad x hx, Nat.cast_nonneg (α := ℝ) L]
    next =>
      rw [zero_mul]
      exact sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (8 * (L:ℝ)))
  refine le_trans ?_ ((tilt_sum Y hY K).trans (ratio L hl hd))
  unfold prob avg
  rw [div_mul_eq_mul_div, sum_mul, ← sum_div, sum_comm (s := (univ : Finset (Fin d → ↥K)))]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => point x) (Nat.cast_nonneg _)

#print axioms tail
end
end Chow.Sharp.Proj
