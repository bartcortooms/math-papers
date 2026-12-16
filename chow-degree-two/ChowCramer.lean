import ChowTargets
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-! Control of the lifted coefficient vector by a frame and Cramer's rule. -/
namespace Chow
noncomputable section
open Finset
open scoped Matrix

variable {d L : ℕ}

/- The determinant has exactly one exceptional column, so the bound for it
   appears just once in each summand of the Leibniz expansion. -/
private theorem numerator (M : Matrix (Fin d) (Fin d) ℝ) (b : Row d)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hM : ∀ i j, |M i j| ≤ D) (hb : ∀ i, |b i| ≤ C) (k : Fin d) :
    |M.cramer b k| ≤ (d.factorial : ℝ) * (D ^ d * C) := by
  rw [Matrix.cramer_apply, Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), D ^ d * C := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
      calc
        _ ≤ ∏ i : Fin d, D * (if i = k then C else 1) := by
          refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          by_cases h : i = k
          · subst i
            rw [Matrix.updateCol_self, if_pos rfl]
            exact (hb _).trans (le_mul_of_one_le_left hC hD)
          · rw [Matrix.updateCol_ne h, if_neg h, mul_one]
            exact hM _ _
        _ = D ^ d * C := by
          rw [prod_mul_distrib]
          simp
    _ = _ := by simp [Fintype.card_perm]

private theorem coefficient_bound (M : Matrix (Fin d) (Fin d) ℝ) (t : Row d)
    (hL : 1000 ≤ L) (hd : d ≤ L)
    (hM : ∀ i j, |M i j| ≤ (L : ℝ)^9)
    (hb : ∀ i, |(M *ᵥ t) i| ≤ (2 : ℝ)^(20*L))
    (hdet : 1 ≤ (L : ℝ)^(15*L) * |M.det|) (k : Fin d) :
    |t k| ≤ (L : ℝ)^(45*L) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl₂ : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hf : (d.factorial : ℝ) ≤ (L : ℝ)^L := by
    calc
      _ ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ (L : ℝ)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
      _ ≤ (L : ℝ)^L := pow_le_pow_right₀ hl hd
  have hnum := numerator M (M *ᵥ t) (one_le_pow₀ hl) (by positivity) hM hb k
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul] at hnum
  calc
    |t k| ≤ ((L : ℝ)^(15*L) * |M.det|) * |t k| :=
      le_mul_of_one_le_left (abs_nonneg _) hdet
    _ = (L : ℝ)^(15*L) * (|M.det| * |t k|) := mul_assoc _ _ _
    _ ≤ (L : ℝ)^(15*L) * ((d.factorial : ℝ) * (((L : ℝ)^9)^d * (2 : ℝ)^(20*L))) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ ≤ (L : ℝ)^(15*L) * ((L : ℝ)^L * (((L : ℝ)^9)^L * (L : ℝ)^(20*L))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hf ?_ (by positivity) (by positivity))
        (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ hl) hd)
        (pow_le_pow_left₀ (by positivity) hl₂ _) (by positivity) (by positivity)
    _ = (L : ℝ)^(45*L) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

variable {ι : Type} [Fintype ι]

private theorem frame_bound (B : Matrix ι (Fin d) ℤ) (V : Matrix (Fin d) (Fin d) ℝ)
    (t : Row d) (hL : 1000 ≤ L) (hd : d ≤ L)
    (hV : ∀ j, energy (liftW B (V j)) ≤ (L : ℝ)^10)
    (ht : ∀ k, |t k| ≤ (L : ℝ)^(45*L)) :
    energy (liftW B (Vᵀ *ᵥ t)) ≤ (L : ℝ)^(150*L) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hdl : (d : ℝ) ≤ L := by exact_mod_cast hd
  have hts : ∑ j, t j ^ 2 ≤ (L : ℝ) * ((L : ℝ)^(45*L))^2 := by
    calc
      _ ≤ ∑ _j : Fin d, ((L : ℝ)^(45*L))^2 := by
        refine sum_le_sum fun j _ => ?_
        rw [← sq_abs (t j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (ht j) 2
      _ = (d : ℝ) * ((L : ℝ)^(45*L))^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdl (by positivity)
  have hVs : ∑ i, ∑ j, (liftW B (V j) i)^2 ≤ (L : ℝ) * (L : ℝ)^10 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : Fin d, (L : ℝ)^10 := sum_le_sum (fun j _ => hV j)
      _ = (d : ℝ) * (L : ℝ)^10 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdl (by positivity)
  have hrepr (i : ι) :
      liftW B (Vᵀ *ᵥ t) i = ∑ j, liftW B (V j) i * t j := by
    let A := B.map fun z => (z : ℝ)
    exact congrFun (Matrix.mulVec_mulVec t A Vᵀ) i
  calc
    energy (liftW B (Vᵀ *ᵥ t))
        ≤ ∑ i, (∑ j, (liftW B (V j) i)^2) * ∑ j, t j ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [hrepr]
      exact sum_mul_sq_le_sq_mul_sq univ (fun j => liftW B (V j) i) t
    _ = (∑ i, ∑ j, (liftW B (V j) i)^2) * ∑ j, t j ^ 2 := (sum_mul ..).symm
    _ ≤ ((L : ℝ) * (L : ℝ)^10) * ((L : ℝ) * ((L : ℝ)^(45*L))^2) :=
      mul_le_mul hVs hts (by positivity) (by positivity)
    _ = (L : ℝ)^(11 + (45*L*2+1)) := by
      rw [← pow_mul, ← pow_succ', ← pow_succ', ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hl (by omega)

theorem cramer : Cramer := by
  intro ι _ _ L d B H V u hL hd hV hHV hu hdet
  let A := H.map fun z => (z : ℝ)
  let M := A * Vᵀ
  have hv : V.det ≠ 0 := by
    intro hv0
    simp [hv0] at hdet
    exact not_le.mpr zero_lt_one hdet
  let t := (Vᵀ)⁻¹ *ᵥ u
  have ht : Vᵀ *ᵥ t = u := by
    have hv' : IsUnit Vᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hv
    dsimp only [t]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv', Matrix.one_mulVec]
  have hMt : M *ᵥ t = A *ᵥ u := by
    change (A * Vᵀ) *ᵥ t = A *ᵥ u
    rw [← Matrix.mulVec_mulVec, ht]
  have hMdet : |M.det| = |detR H| * |V.det| := by
    unfold M A detR
    rw [Matrix.det_mul, Matrix.det_transpose, abs_mul, Int.cast_det]
  rw [← ht]
  refine frame_bound B V t hL hd hV ?_
  refine coefficient_bound M t hL hd hHV ?_ ?_
  · rw [hMt]
    exact hu
  · rw [hMdet]
    exact hdet

#print axioms Chow.cramer
end
end Chow
