import ExpectedAck
import DGrowth
import UMain

/-! The two mandatory iterations in the seed pay for the increase
in the starting argument as well as a full Ackermann row. -/
namespace Hierarchy
noncomputable section
open Chow.Deg

private theorem ack_shift (m n k : ℕ) : ack m n + k ≤ ack m (n+k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (ack_strictMono_right _ (Nat.lt_succ_self _))

theorem bits_ack_lower (r j : ℕ) :
    start r + 3 + ack (r+2) (j+1) ≤ bits r (start r+j) := by
  induction r generalizing j with
  | zero =>
    have hlog : 16 ≤ Nat.log 2 (start 0+j) :=
      Nat.le_log_of_pow_le (by decide) (Nat.le_add_right (start 0) j)
    have h := Nat.mul_le_mul_left (start 0+j) (show 6 ≤ Nat.log 2 (start 0+j) - 10 by omega)
    rw [bits, ack_two]
    unfold start at *
    omega
  | succ r ih =>
    have step {u x : ℕ} (h : start r+3+u ≤ x) :
        start (r+1) + 3 + ack (r+2) u ≤ bits r x := by
      have hh := (ih (u+3)).trans (bits_mono r (by omega : start r+(u+3) ≤ x))
      have ha := ack_shift (r+2) u 4
      rw [show u+3+1 = u+4 by omega] at hh
      unfold start at *
      omega
    change start (r+1) + 3 + ack (r+2+1) (j+1) ≤ _
    induction j with
    | zero =>
      rw [Nat.add_zero (start (r+1)), bits_start r, ack_succ_succ (r+2) 0, ack_succ_zero (r+2)]
      exact step (ih 0)
    | succ j hj =>
      rw [← Nat.add_assoc (start (r+1)), bits_step r _ (by omega), ack_succ_succ]
      apply step
      unfold start at *
      omega

theorem BooleanExample.mono {d L M N : ℕ} (h : BooleanExample d L N) (hm : M ≤ N) :
    BooleanExample d L M := by
  obtain ⟨ι, _, _, p, g, hp, hg, hm', hsq⟩ := h
  exact ⟨ι, inferInstance, inferInstance, p, g, hp, hg, hm', hsq.trans
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hm)) _)⟩

private theorem lower_at {r j L : ℕ}
    (h : BooleanExample (r+1) L (bits r (start r+j))) :
    BooleanExample (r+1) L (ack (r+2) (j+1)) :=
  h.mono ((Nat.le_add_left _ _).trans (bits_ack_lower r j))

theorem ack_lower : AckLower := by
  constructor
  · intro d L hd hL
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have h := lower_at (boolean_lower.2.1 r (L-65538) (by omega))
    rw [show 65538+(L-65538) = L by omega, show L-65538+1 = L-65537 by omega] at h
    exact h
  · intro d L hd hL
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have h := lower_at (boolean_lower.2.2 r (L-3) hd)
    rw [show 3+(L-3) = L by omega, show L-3+1 = L-2 by omega] at h
    exact h

theorem no_primitive_budget : NoPrimitiveBudget := by
  intro F hF
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp hF)
  refine ⟨28*65539 + m+1, fun d hd => ?_⟩
  apply (ack_lower.2 d 3 (by omega) le_rfl).mono
  have ha : ack m d ≤ ack (d+1) 0 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [ack_succ_zero, show (1:ℕ) = 0+1 by rfl, ack_succ_succ]
    exact ack_le_ack (by omega) (lt_ack_left _ _).le
  exact (hm d).trans_le (ha.trans (ack_mono_right _ (Nat.zero_le _)))

#print axioms Hierarchy.bits_ack_lower
#print axioms Hierarchy.ack_lower
#print axioms Hierarchy.no_primitive_budget

end
end Hierarchy

