import ExactTarget
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Join the positive-row blocks in the binary expansion of the dimension. -/
namespace Chow.Exact
namespace WholeProof

private theorem increase {k m e C : ℕ}
    (h : 2^(k*m) ≤ 2^e * C^2) (he : e + m ≤ 6*m + 2^(k+1)) :
    2^((k+1)*m) ≤ 2^(6*m + 2^(k+1)) * C^2 := by
  calc
    _ = 2^(k*m) * 2^m := by rw [Nat.add_mul, one_mul, pow_add]
    _ ≤ 2^e * C^2 * 2^m := Nat.mul_le_mul_right _ h
    _ = 2^(e+m) * C^2 := by rw [pow_add, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)

private theorem join {k a b C D E : ℕ}
    (ha : 2^(k*a) ≤ 2^(4*a) * C^2)
    (hb : 2^(k*b) ≤ 2^(6*b + a) * D^2) (hc : C * D ≤ 2 * E) :
    2^(k*(a+b)) ≤ 2^(4*a + (6*b + a) + 2) * E^2 := by
  calc
    _ = 2^(k*a) * 2^(k*b) := by rw [Nat.mul_add, pow_add]
    _ ≤ (2^(4*a) * C^2) * (2^(6*b + a) * D^2) := Nat.mul_le_mul ha hb
    _ = 2^(4*a + (6*b + a)) * (C * D)^2 := by rw [pow_add]; ring
    _ ≤ 2^(4*a + (6*b + a)) * (2 * E)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = _ := by rw [pow_add (2 : ℕ) (4*a + (6*b + a)) 2, mul_pow, mul_assoc]

private theorem build (power : PowerBlock) (glue : Glue) (k m : ℕ)
    (hm : 1 ≤ m) (hmax : m < 2^k) :
    ∃ C, 1 ≤ C ∧ block m C ∧ 2^(k*m) ≤ 2^(6*m + 2^k) * C^2 := by
  induction k generalizing m with
  | zero => rw [pow_zero] at hmax; omega
  | succ k ih =>
    rw [pow_succ] at hmax
    rcases lt_trichotomy m (2^k) with h | rfl | h
    · obtain ⟨C, hC, hc, hbound⟩ := ih m hm h
      exact ⟨C, hC, hc, increase hbound (by rw [pow_succ]; omega)⟩
    · obtain ⟨C, hC, hc, hbound⟩ := power k
      exact ⟨C, hC, hc, increase hbound (by rw [pow_succ]; omega)⟩
    · let r := m - 2^k
      have hr : 1 ≤ r := by unfold r; omega
      have hsum : 2^k + r = m := Nat.add_sub_of_le h.le
      have ha : 1 ≤ 2^k := by omega
      obtain ⟨C, hC, hc, hleft⟩ := power k
      obtain ⟨D, hD, hd, hright⟩ := ih r hr (by omega)
      obtain ⟨E, hE, he, hprod⟩ := glue (2^k) r C D ha hr hC hD hc hd
      have hbound := join hleft hright hprod
      rw [hsum] at he hbound
      exact ⟨E, hE, he, increase hbound (by rw [pow_succ]; omega)⟩

end WholeProof

open WholeProof in
theorem whole_eight (power : PowerBlock) (glue : Glue) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C, 1 ≤ C ∧ block m C ∧ m^m ≤ 2^(8*m) * C^2 := by
  have hlo := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  obtain ⟨C, hC, hc, hbound⟩ := build power glue _ m hm hhi
  refine ⟨C, hC, hc, ?_⟩
  calc
    _ ≤ (2^(Nat.log 2 m + 1))^m := Nat.pow_le_pow_left hhi.le _
    _ = 2^((Nat.log 2 m + 1)*m) := (pow_mul _ _ _).symm
    _ ≤ 2^(6*m + 2^(Nat.log 2 m + 1)) * C^2 := hbound
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by rw [pow_succ]; omega))

theorem whole : PowerBlock → Glue → Whole := by
  intro power glue m hm
  obtain ⟨C, hC, hc, hbound⟩ := whole_eight power glue m hm
  exact ⟨C, hC, hc, hbound.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

#print axioms whole_eight
#print axioms whole

end Chow.Exact
