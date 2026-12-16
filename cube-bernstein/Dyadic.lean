import ExpectedCube
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Primitive roots for the finite circles used in coefficient extraction. -/
namespace CubeBernstein

/-- A half-turn at step 2^n rules out every earlier return to 1.
For an even candidate exponent, square the base and halve the exponent.
An odd exponent would preserve the half-turn. -/
private theorem no_return (n : ℕ) (u : ℂ) (hu : u ^ (2^n : ℕ) = -1)
    (j : ℕ) (hj : 0 < j) (hlt : j < 2^(n+1)) : u ^ j ≠ 1 := by
  induction n generalizing u j with
  | zero =>
    norm_num at hu hlt
    rw [show j = 1 by omega, pow_one, hu]
    norm_num
  | succ n ih =>
    intro he
    obtain ⟨k, hk|hk⟩ := Nat.even_or_odd' j
    · have hsq : (u ^ (2:ℕ)) ^ (2^n : ℕ) = -1 := by
        rw [← pow_mul, ← pow_succ']
        exact hu
      rw [pow_succ 2 (n+1)] at hlt
      apply ih (u ^ (2:ℕ)) hsq k (by omega) (by omega)
      rw [← pow_mul, ← hk, he]
    · have h : (u ^ (2^(n+1) : ℕ)) ^ j = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
      rw [hu, hk, pow_succ, pow_mul] at h
      norm_num at h

theorem dyadic (n : ℕ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω ^ (2^n : ℕ) = 1 ∧
      ∀ j : ℕ, 0 < j → j < 2^n → ω ^ j ≠ 1 := by
  cases n with
  | zero =>
    refine ⟨1, norm_one, one_pow _, ?_⟩
    intro j hj hlt
    omega
  | succ n =>
    let ω := (-1 : ℂ) ^ (((2^n : ℕ) : ℂ)⁻¹)
    have hn : (2^n : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
    have hω : ω ^ (2^n : ℕ) = -1 := Complex.cpow_nat_inv_pow _ hn
    refine ⟨ω, ?_, ?_, no_return n ω hω⟩
    · apply (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hn).mp
      rw [← Complex.norm_pow, hω, norm_neg, norm_one]
    · rw [pow_succ 2 n, pow_mul, hω]
      norm_num

#print axioms dyadic

end CubeBernstein
