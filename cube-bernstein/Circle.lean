import ExpectedCube
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-! The average of a vector over a finite circle, weighted by the
conjugate phases, inherits the same counting-measure ℓᵖ bound.
Only integer powers occur, and the argument allows the zero vector. -/

namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate

private theorem young_nat (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((n+1 : ℕ) : ℝ) * a^n * b ≤ (n : ℝ) * a^(n+1) + b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 0 ≤ (a-b) * (a^(n+1)-b^(n+1)) := by
      rcases le_total b a with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hb h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ ha h _))
    have step := mul_le_mul_of_nonneg_left ih ha
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at hd step ⊢
    linarith only [hd, step]

variable {X : Type} [Fintype X]

/-- Young's inequality for the norming functional, with p = 4r+2. -/
theorem young (r : ℕ) (u v : X → ℂ) :
    ((4*r+2 : ℕ) : ℝ) * ‖pairing r u v‖ ≤
      ((4*r+1 : ℕ) : ℝ) * moment (4*r+2) u + moment (4*r+2) v := by
  unfold pairing moment
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)) ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [norm_mul, Complex.norm_conj, norm_mul, norm_pow,
      Complex.norm_of_nonneg (norm_nonneg _), ← pow_succ, ← mul_assoc]
  exact young_nat (4*r+1) (norm_nonneg _) (norm_nonneg _)

private theorem circle_self (r : ℕ) (u : X → ℂ) :
    ‖pairing r u u‖ = moment (4*r+2) u := by
  have he : pairing r u u = (moment (4*r+2) u : ℂ) := by
    unfold pairing moment
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul, map_pow, Complex.conj_ofReal, mul_assoc,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        pow_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [he, Complex.norm_of_nonneg]
  exact sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _

/-- A finite Fourier coefficient of a vector-valued function on the
circle has moment at most the maximum moment among the sample points. -/
theorem circle (r : ℕ) (g : ℂ → X → ℂ) (v : X → ℂ) (M : ℝ)
    (N : ℕ) (ω : ℂ) (hN : 0 < N) (hw : ‖ω‖ = 1)
    (hm : ∀ i : ℕ, i < N → moment (4*r+2) (g (ω ^ i)) ≤ M)
    (he : ∀ x, (∑ i ∈ Finset.range N, conj (ω ^ i) * g (ω ^ i) x) = (N:ℂ) * v x) :
    moment (4*r+2) v ≤ M := by
  let p := 4*r+2
  let q := 4*r+1
  let z (i : ℕ) := conj (ω ^ i) * pairing r v (g (ω ^ i))
  have avg : ∑ i ∈ range N, z i = (N : ℂ) * pairing r v v := by
    unfold z pairing
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm (N : ℂ), ← he x, mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _
  have one (i : ℕ) (hi : i ∈ range N) :
      (p : ℝ) * ‖z i‖ ≤ (q : ℝ) * moment p v + M := by
    unfold z
    rw [norm_mul, Complex.norm_conj, norm_pow, hw, one_pow, one_mul]
    exact (young r v (g (ω ^ i))).trans (add_le_add_right (hm i (mem_range.mp hi)) _)
  have hc : (N : ℝ) * ((p : ℝ) * moment p v) ≤
      (N : ℝ) * ((q : ℝ) * moment p v + M) := by
    calc
      _ = (p : ℝ) * ‖∑ i ∈ range N, z i‖ := by
        rw [avg, norm_mul, Complex.norm_natCast, circle_self, mul_left_comm]
      _ ≤ (p : ℝ) * ∑ i ∈ range N, ‖z i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ _i ∈ range N, ((q : ℝ) * moment p v + M) := by
        rw [mul_sum]
        exact sum_le_sum one
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]
  have h := le_of_mul_le_mul_left hc (Nat.cast_pos.mpr hN)
  have hp : (p : ℝ) = (q : ℝ)+1 := Nat.cast_succ q
  rw [hp, add_mul, one_mul, add_le_add_iff_left] at h
  exact h

#print axioms young
#print axioms circle

end
end CubeBernstein
