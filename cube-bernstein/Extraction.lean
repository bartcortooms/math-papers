import ExpectedCube
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

/-! Exact linear coefficient extraction for a finite geometric sum. -/
namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate

private theorem phase_cancel (z : ℂ) (N : ℕ) (h : z ^ N = 1) (hne : z ≠ 1) :
    (∑ i ∈ range N, z ^ i) = 0 := by
  have hc := geom_sum_mul z N
  rw [h, sub_self] at hc
  exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hne)

theorem extract (N : ℕ) (hN : 1 < N) (ω : ℂ)
    (hw : ‖ω‖ = 1) (hn : ω ^ N = 1)
    (hp : ∀ j : ℕ, 0 < j → j < N → ω ^ j ≠ 1) (t : ℂ) :
    (∑ i ∈ range N, conj (ω ^ i) * (∑ j ∈ range N, (t * ω ^ i) ^ j)) =
      (N : ℂ) * t := by
  simp only [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem 1 (mem_range.mpr hN)]
  · have key (i : ℕ) : conj (ω ^ i) * (t * ω ^ i) ^ (1 : ℕ) = t := by
      rw [pow_one, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, norm_pow, hw, one_pow, one_pow, Complex.ofReal_one, mul_one]
    simp only [key, sum_const, card_range, nsmul_eq_mul]
  · intro j hj hj1
    cases j with
    | zero =>
      have h := phase_cancel ω N hn (by simpa using hp 1 Nat.one_pos hN)
      simp only [pow_zero, mul_one, ← map_sum, h, map_zero]
    | succ k =>
      have hzero : (∑ i ∈ range N, (ω ^ k) ^ i) = 0 :=
        phase_cancel _ _ (by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow])
          (hp k (by omega) (by have := mem_range.mp hj; omega))
      have key (i : ℕ) :
          conj (ω ^ i) * (t * ω ^ i) ^ (k+1) = t^(k+1) * (ω ^ k) ^ i := by
        rw [mul_pow, pow_succ (ω ^ i), mul_left_comm, mul_left_comm (conj (ω ^ i)),
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow, hw,
          one_pow, one_pow, Complex.ofReal_one, mul_one, ← pow_mul, Nat.mul_comm, pow_mul]
      simp only [key, ← mul_sum, hzero, mul_zero]

#print axioms extract

end
end CubeBernstein
