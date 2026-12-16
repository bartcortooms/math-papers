import ChowFourierBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

/-! Nearby frequencies with large Fourier coefficients have small lifted energy. -/

namespace Chow
noncomputable section
open Finset

private lemma cos_pair {u v t : ℝ} (hdiff : u - v = 2 * Real.pi * t)
    (ht : |t| ≤ 1 / 10) :
    |Real.cos u * Real.cos v| ≤ Real.exp (-(t ^ 2)) := by
  have hp := Real.pi_pos
  have hs : |u - v| ≤ Real.pi / 2 := by
    rw [hdiff, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    nlinarith
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hs)
  have he : Real.cos (u - v) + Real.cos (u + v) = 2 * (Real.cos u * Real.cos v) := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hquad : 2 / Real.pi ^ 2 * (u - v) ^ 2 = 8 * t ^ 2 := by
    rw [hdiff]
    field_simp
    ring
  have hu := Real.cos_le_one_sub_mul_cos_sq (show |u - v| ≤ Real.pi by linarith)
  rw [hquad] at hu
  calc
    _ ≤ (1 + Real.cos (u - v)) / 2 := by
      apply abs_le.mpr
      constructor
      · linarith [Real.neg_one_le_cos (u + v)]
      · linarith [Real.cos_le_one (u + v)]
    _ ≤ -(t ^ 2) + 1 := by linarith [sq_nonneg t]
    _ ≤ _ := Real.add_one_le_exp _

variable {ι : Type} {L d : ℕ}

private lemma phase_gap (p : ℕ) (B : Matrix ι (Fin d) ℤ) (a b : Vec d) (i : ι) :
    phase p B a i - phase p B b i =
      2 * Real.pi * liftW B (fun j => ((a j : ℝ) - (b j : ℝ)) / (p : ℝ)) i := by
  simp only [phase, liftW, sub_div, mul_sub, sum_sub_distrib]

private lemma close_row (B : Matrix ι (Fin d) ℤ) (hL : 1000 ≤ L) (hd : d ≤ L)
    (hB : ∀ i j, |B i j| ≤ 1) (a b : Vec d)
    (hab : ∀ j, |(a j : ℝ) - (b j : ℝ)| * (10 * (L : ℝ)) ≤ (modulus L : ℝ)) (i : ι) :
    |liftW B (fun j => ((a j : ℝ) - (b j : ℝ)) / (modulus L : ℝ)) i| ≤ 1 / 10 := by
  have hlarge : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : 0 < 10 * (L : ℝ) := by linarith
  have hp : 0 < (modulus L : ℝ) := by unfold modulus; positivity
  unfold liftW
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin d, (1 : ℝ) / (10 * (L : ℝ)) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_div, abs_of_pos hp]
      have hentry : |(B i j : ℝ)| ≤ 1 := by exact_mod_cast hB i j
      apply (mul_le_of_le_one_left (by positivity) hentry).trans
      rw [div_le_div_iff₀ hp hpos, one_mul]
      exact hab j
    _ = (d : ℝ) * (1 / (10 * (L : ℝ))) := by simp
    _ ≤ 1 / 10 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos]
      have hdim : (d : ℝ) ≤ L := by exact_mod_cast hd
      linarith

private lemma frequency_floor (L d : ℕ) :
    Real.exp (-(10 * (L : ℝ) * d)) ≤ 1 / (modulus L : ℝ)^d := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by unfold modulus; positivity)
  have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ = ((2 : ℝ)^(10*L))^d := by simp [modulus]
    _ ≤ (Real.exp 1 ^ (10*L))^d :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase _) _
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

theorem cf_energy {ι : Type} [Fintype ι] [DecidableEq ι] {L d : ℕ}
    (B : Matrix ι (Fin d) ℤ) (hL : 1000 ≤ L)
    (hd : d ≤ L) (hB : small B L) (a b : Vec d)
    (ha : 1 / (modulus L : ℝ)^d ≤ |cf (modulus L) B a|)
    (hb : 1 / (modulus L : ℝ)^d ≤ |cf (modulus L) B b|)
    (hab : ∀ j, |(a j : ℝ) - (b j : ℝ)| * (10 * (L : ℝ)) ≤ (modulus L : ℝ)) :
    energy (liftW B (fun j => ((a j : ℝ) - (b j : ℝ)) / (modulus L : ℝ))) ≤ (L : ℝ)^10 := by
  let x := liftW B (fun j => ((a j : ℝ) - (b j : ℝ)) / (modulus L : ℝ))
  have hprod : |cf (modulus L) B a| * |cf (modulus L) B b| ≤ Real.exp (-energy x) := by
    unfold cf energy
    rw [← abs_mul, ← prod_mul_distrib, abs_prod, ← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
      cos_pair (phase_gap _ B a b i) (close_row B hL hd hB.1 a b hab i)
  have hf := frequency_floor L d
  have htotal : Real.exp (-(10 * (L : ℝ) * d) + -(10 * (L : ℝ) * d)) ≤
      Real.exp (-energy x) := by
    rw [Real.exp_add]
    exact (mul_le_mul (hf.trans ha) (hf.trans hb) (Real.exp_pos _).le (abs_nonneg _)).trans hprod
  have hlarge : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hdim : (d : ℝ) ≤ L := by exact_mod_cast hd
  calc
    energy x ≤ (L : ℝ)^3 := by
      have henergy := Real.exp_le_exp.mp htotal
      nlinarith [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (α := ℝ) L),
        mul_nonneg (show 0 ≤ (L : ℝ) - 20 by linarith) (sq_nonneg (L : ℝ))]
    _ ≤ (L : ℝ)^10 := pow_le_pow_right₀ (by linarith) (by decide)

#print axioms cf_energy

end
end Chow
