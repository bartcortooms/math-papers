import Circle
import Mathlib.Tactic.Ring

/-! A resolvent estimate restricted to vectors of bounded degree. We use its
    implication for finite geometric sums, so no inverse operator is needed. -/
namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate

theorem moment_mul {X : Type} [Fintype X] (p : ℕ) (u : X → ℂ) (z : ℂ) :
    moment p (fun x => z * u x) = ‖z‖^p * moment p u := by
  simp only [moment, norm_mul, mul_pow, mul_sum]

private theorem pair_self {X : Type} [Fintype X] (r : ℕ) (u : X → ℂ) :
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

theorem resolvent (H : EnergyEstimate) {I : Type} [Fintype I] [DecidableEq I]
    (r d : ℕ) (u v : Point I → ℂ) (z : ℂ)
    (hu : low d u) (hv : ∀ x, u x - z * lap u x = v x)
    (hz : 2 * ‖z‖ * (4 * (2*(r : ℝ)+1) * d) = 1) :
    moment (4*r+2) u ≤ 2 ^ (4*r+2) * moment (4*r+2) v := by
  let w := fun x => (2 : ℂ) * v x
  have he : 2 * pairing r u u = pairing r u w + 2 * z * pairing r u (lap u) := by
    unfold pairing w
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← hv]
    ring
  have ha := norm_add_le (pairing r u w) (2 * z * pairing r u (lap u))
  rw [← he, norm_mul, pair_self, norm_mul, norm_mul, Complex.norm_ofNat] at ha
  have hb := mul_le_mul_of_nonneg_left (H r d u hu)
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (norm_nonneg z))
  rw [← mul_assoc, hz, one_mul] at hb
  have hc : moment (4*r+2) u ≤ ‖pairing r u w‖ := by linarith only [ha, hb]
  have hy := young r u w
  have hp := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (4*r+2))
  have hd : moment (4*r+2) u ≤ moment (4*r+2) w := by
    push_cast at hp hy
    linarith only [hp, hy]
  simpa only [w, moment_mul, Complex.norm_ofNat] using hd

#print axioms resolvent
end
end CubeBernstein
