import ChowInterfaces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Lower bound on the determinant product from the mass captured by active rows. -/

namespace Chow
noncomputable section
open Finset

private theorem view_mass {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (B : Matrix ι (Fin d) ℤ) (A : Finset (Vec d)) :
    prob (fun x => view B x ∈ A) = ∑ y ∈ A, prob (fun x => view B x = y) := by
  classical
  unfold prob avg
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  dsimp only
  split
  next hx =>
    rw [sum_eq_single_of_mem (view B x) hx]
    · simp
    · intro y _ hne
      simp [hne.symm]
  next hx =>
    symm
    apply sum_eq_zero
    intro y hy
    have hne : view B x ≠ y := fun h => hx (h.symm ▸ hy)
    simp [hne]

private theorem absorb_factors {L d : ℕ} (hL : 1000 ≤ L) (hd : d ≤ L) :
    ((2:ℝ)^L * 2) * (3^d * (L:ℝ)^(10*L)) ≤ (L:ℝ)^(15*L) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl₂ : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hl₃ : (3:ℝ) ≤ L := by exact_mod_cast (show 3 ≤ L by omega)
  calc
    _ ≤ ((L:ℝ)^L * L) * ((L:ℝ)^d * (L:ℝ)^(10*L)) :=
      mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hl₂ _) hl₂ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl₃ _) (by positivity))
        (by positivity) (by positivity)
    _ = (L:ℝ)^(L+1+(d+10*L)) := by rw [← pow_succ, ← pow_add, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hl (by omega)

theorem determinants : Determinants := by
  intro ι _ _ L d B A H V hL hd hpoint hcount hmass
  have h : 1 / ((2:ℝ)^L * 2) ≤ (3^d * |detR H|) * ((L:ℝ)^(10*L) * |V.det|) := by
    rw [← div_div]
    refine hmass.trans ?_
    rw [view_mass]
    calc
      _ ≤ ∑ _y ∈ A, (L:ℝ)^(10*L) * |V.det| := sum_le_sum fun y _ => hpoint y
      _ = (A.card : ℝ) * ((L:ℝ)^(10*L) * |V.det|) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
  calc
    1 ≤ (3^d * |detR H|) * ((L:ℝ)^(10*L) * |V.det|) * ((2:ℝ)^L * 2) :=
      (div_le_iff₀ (by positivity)).mp h
    _ = (((2:ℝ)^L * 2) * (3^d * (L:ℝ)^(10*L))) * (|detR H| * |V.det|) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_factors hL hd) (by positivity)

#print axioms determinants

end
end Chow
