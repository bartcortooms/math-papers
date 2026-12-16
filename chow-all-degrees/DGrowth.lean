import DRecTarget
import HierarchyIterate

/-! Uniform growth and monotonicity of the precision hierarchy. -/
namespace Chow.Deg
open Hierarchy

private theorem iter_seed (r n : ℕ) : start r ≤ (bits r)^[n] (start r) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := bits_growth r _ ih
    omega

private theorem iter_mono (r : ℕ) {m n : ℕ} (h : m ≤ n) :
    (bits r)^[m] (start r) ≤ (bits r)^[n] (start r) := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have h := bits_growth r _ (iter_seed r n)
    omega

theorem bits_mono (r : ℕ) {u v : ℕ} (h : u ≤ v) :
    Hierarchy.bits r u ≤ Hierarchy.bits r v := by
  cases r with
  | zero =>
    rw [bits, bits]
    exact Nat.div_le_div_right (Nat.mul_le_mul h
      (Nat.sub_le_sub_right (Nat.log_mono_right h) _))
  | succ r =>
    rw [bits, bits]
    exact iter_mono r (Nat.sub_le_sub_right h _)

theorem bits_step (r u : ℕ) (hu : Hierarchy.start (r+1) ≤ u) :
    Hierarchy.bits (r+1) (u+1) = Hierarchy.bits r (Hierarchy.bits (r+1) u) := by
  have h : u+1 - (start r + 1) = (u - (start r + 1)) + 1 := by
    unfold start at *
    omega
  rw [bits, bits, h, Function.iterate_succ_apply']

private theorem bits_double (r u : ℕ) (hu : start (r+1) ≤ u) :
    2 * bits (r+1) u ≤ bits (r+1) (u+1) := by
  rw [bits_step r u hu]
  apply bits_growth
  rw [bits]
  exact iter_seed r _

theorem bits_start (r : ℕ) :
    Hierarchy.bits (r+1) (Hierarchy.start (r+1)) =
      Hierarchy.bits r (Hierarchy.bits r (Hierarchy.start r)) := by
  have h : start (r+1) - (start r + 1) = 2 := by unfold start; omega
  rw [bits, h]
  rfl

theorem bits_seed_lower (r : ℕ) :
    4 * Hierarchy.start r ≤ Hierarchy.bits (r+1) (Hierarchy.start (r+1)) := by
  rw [bits_start]
  have h := bits_growth r (start r) le_rfl
  have h' := bits_growth r (bits r (start r)) (by omega)
  omega

private theorem bits_four (r u : ℕ) (hu : 4*start r ≤ u) : 4*u ≤ bits r u := by
  cases r with
  | zero =>
    have hl : 18 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) hu
    have hm := Nat.mul_le_mul_left u (show 8 ≤ Nat.log 2 u - 10 by omega)
    rw [bits]
    omega
  | succ r =>
    have : 2 ≤ start (r+1) := by unfold start; omega
    have hs : start (r+1) ≤ u-2 := by omega
    have h := bits_growth _ _ hs
    have h₁ := bits_double r _ hs
    have h₂ := bits_double r (u-2+1) (by omega)
    rw [show u-2+1+1 = u by omega] at h₂
    omega

/-- From the first argument in the stated range the next step already
quadruples, since the two seed iterations reach the preceding threshold. -/
theorem bits_large_from (r : ℕ) (hr : 1 ≤ r) (u : ℕ) (hu : 2*Hierarchy.start r ≤ u) :
    2^u ≤ Hierarchy.bits r u := by
  cases r with
  | zero => omega
  | succ r =>
    let m := start (r+1)
    have ht (k : ℕ) : start (r+1) ≤ m+k := Nat.le_add_right _ _
    have hpow (k : ℕ) : 2^(2*k) ≤ bits (r+1) (m+k) := by
      induction k with
      | zero =>
        have h := bits_growth _ _ (ht 0)
        rw [Nat.mul_zero, pow_zero]
        unfold m start at *
        omega
      | succ k ih =>
        have h₁ := (bits_seed_lower r).trans (bits_mono _ (ht k))
        have h₂ := bits_four r _ h₁
        rw [← Nat.add_assoc, bits_step r _ (ht k), Nat.mul_succ, pow_add]
        omega
    change 2*m ≤ u at hu
    have h := hpow (u-m)
    rw [show m + (u-m) = u by omega] at h
    exact (Nat.pow_le_pow_right (by decide) (by omega : u ≤ 2*(u-m))).trans h

theorem bits_large_at (r : ℕ) (hr : 1 ≤ r) (u : ℕ) (hu : 2^25+100*r ≤ u) :
    2^u ≤ Hierarchy.bits r u := by
  exact bits_large_from r hr u (by unfold start; omega)

theorem bits_large (r : ℕ) (hr : 1 ≤ r) :
    ∃ U : ℕ, ∀ u : ℕ, U ≤ u → 2^u ≤ Hierarchy.bits r u :=
  ⟨2*start r, bits_large_from r hr⟩

#print axioms bits_mono
#print axioms bits_step
#print axioms bits_large_at
#print axioms bits_large
end Chow.Deg
