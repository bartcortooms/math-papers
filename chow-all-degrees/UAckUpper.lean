import DGrowth
import Mathlib.Computability.Ackermann

/-! Upper comparison of the precision hierarchy with the two-argument
Ackermann function. The shift accounts for the two seed iterations and,
in the lowest ranks, the cost of reaching a sufficiently large seed. -/
namespace Hierarchy

namespace AckUpperProof

private theorem level_zero (x k : ℕ) (hx : x ≤ 2^(k^2)) :
    bits 0 x ≤ 2^((k+1)^2) := by
  have hl : Nat.log 2 x ≤ k^2 := by
    apply (Nat.log_mono_right hx).trans
    rw [Nat.log_pow (by decide : 1 < 2)]
  have hk : k^2 ≤ 2^(k*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _
  rw [bits]
  calc
    _ ≤ x * (Nat.log 2 x - 10) := Nat.div_le_self _ _
    _ ≤ 2^(k^2) * 2^(k*2) := Nat.mul_le_mul hx
      ((Nat.sub_le _ _).trans (hl.trans hk))
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem power_iter (i : ℕ) :
    (bits 0)^[i] (start 0) ≤ 2^((16+i)^2) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact (show start 0 ≤ 2^16 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact level_zero _ _ ih

theorem level_one (x : ℕ) (hx : 16 ≤ x) : bits 1 x ≤ 2^(x^2) := by
  rw [bits]
  apply (power_iter _).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by unfold start; omega) _)

private theorem iterate_seed (r i : ℕ) :
    start r ≤ (bits r)^[i] (start r) := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := bits_growth r _ ih
    omega

private theorem iterate_value (r j : ℕ) :
    bits (r+1) (start (r+1)+j) = (bits r)^[j+2] (start r) := by
  have h : start (r+1)+j - (start r + 1) = j+2 := by unfold start; omega
  rw [bits, h]

private theorem exp_ack_three (x : ℕ) : 2^(x+1) ≤ ack 3 x := by
  have hp : 0 < (2:ℕ)^x := by positivity
  rw [ack_three, pow_add, pow_add]
  omega

/-- No evaluation of the large closed Ackermann value is needed. -/
private theorem seed_four : 2^41 ≤ ack 4 2 := by
  have h₀ : ack 4 0 = 13 := by
    rw [ack_succ_zero 3, ack_three]
    decide
  have h₁ : 40 ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, h₀, ack_three]
    decide
  rw [ack_succ_succ 3 1]
  exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h₁ 1)).trans
    (exp_ack_three _)

private theorem square_iter (i : ℕ) :
    2 * ((bits 1)^[i] (start 1))^2 ≤ ack 4 (2+i) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact (show 2 * start 1 ^ 2 ≤ 2^41 by decide).trans seed_four
  | succ i ih =>
    let x := (bits 1)^[i] (start 1)
    have hx : 16 ≤ x := (show 16 ≤ start 1 by decide).trans (iterate_seed 1 i)
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, ack_succ_succ 3 (2+i)]
    calc
      _ ≤ 2 * (2^(x^2))^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (level_one x hx) _)
      _ = 2^(2*x^2+1) := by rw [← pow_mul, Nat.mul_comm (x^2), pow_succ' 2 (2*x^2)]
      _ ≤ 2^(ack 4 (2+i)+1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ih 1)
      _ ≤ _ := exp_ack_three _

theorem rank_two (j : ℕ) : bits 2 (start 2+j) ≤ ack 4 (j+4) := by
  rw [iterate_value 1 j, show j+4 = 2+(j+2) by omega]
  apply le_trans _ (square_iter (j+2))
  have h := iterate_seed 1 (j+2)
  have hp : 0 < (bits 1)^[j+2] (start 1) := (show 0 < start 1 by decide).trans_le h
  rw [sq]
  exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem seed_grow (k n : ℕ) :
    ack (k+3) n + 3 ≤ ack (k+1+3) n := by
  calc
    _ ≤ k+2 + ack (k+3) n + 1 := by omega
    _ ≤ ack (k+2) (ack (k+3) n) := add_add_one_le_ack _ _
    _ = ack (k+3) (n+1) := (ack_succ_succ _ _).symm
    _ ≤ _ := ack_succ_right_le_ack_succ_left _ _

theorem seed (k n : ℕ) (hk : 1 ≤ k) (hkn : 3 ≤ k+n) :
    start k ≤ ack (k+3) n := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact (show start 1 ≤ 2^41 by decide).trans
      (seed_four.trans (ack_mono_right 4 (by omega)))
  | succ k hk ih =>
    by_cases h : 3 ≤ k+n
    · rw [show start (k+1) = start k + 3 by unfold start; omega]
      exact (Nat.add_le_add_right (ih h) 3).trans (seed_grow k n)
    have hsmall : k+1 ≤ 3 := by omega
    have hbig : 2^41 ≤ ack (k+3) (n+1) := by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact seed_four.trans (ack_mono_right _ (by omega))
      · apply le_trans _ (ack_mono_right 5 (show 1 ≤ n+1 by omega))
        rw [ack_succ_succ 4 0]
        exact seed_four.trans (ack_mono_right 4 (one_lt_ack_succ_left 4 0))
    exact (show start (k+1) ≤ 2^41 by unfold start; omega).trans
      (hbig.trans (ack_succ_right_le_ack_succ_left _ _))

theorem lift_rank (k n : ℕ) (hs : start k ≤ ack (k+3) n)
    (ih : ∀ j, bits k (start k+j) ≤ ack (k+2) (j+4)) (j : ℕ) :
    bits (k+1) (start (k+1)+j) ≤ ack (k+3) (n+(j+2)) := by
  have hstep (x : ℕ) (hx : start k ≤ x) : bits k x ≤ ack (k+2) x := by
    have h := ih (x - start k)
    rw [Nat.add_sub_of_le hx] at h
    exact h.trans (ack_mono_right _ (by unfold start at *; omega))
  have hiter (i : ℕ) : (bits k)^[i] (start k) ≤ ack (k+3) (n+i) := by
    induction i with
    | zero => exact hs
    | succ i hi =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc, ack_succ_succ (k+2) (n+i)]
      exact (hstep _ (iterate_seed k i)).trans (ack_mono_right _ hi)
  rw [iterate_value]
  exact hiter _

end AckUpperProof

open AckUpperProof in
theorem bits_ack_upper (r j : ℕ) (hr : 2 ≤ r) :
    bits r (start r+j) ≤ ack (r+2) (j+4) := by
  induction r, hr using Nat.le_induction generalizing j with
  | base => exact rank_two j
  | succ k hk ih =>
    rw [show j+4 = 2+(j+2) by omega]
    exact lift_rank k 2 (seed k 2 (by omega) (by omega)) ih j

theorem bits_ack_upper_three (r j : ℕ) (hr : 3 ≤ r) :
    bits r (start r+j) ≤ ack (r+2) (j+3) := by
  obtain ⟨k,hk,rfl⟩ : ∃ k, 2 ≤ k ∧ r = k+1 := ⟨r-1, by omega, by omega⟩
  rw [show j+3 = 1+(j+2) by omega]
  exact AckUpperProof.lift_rank k 1 (AckUpperProof.seed k 1 (by omega) (by omega))
    (fun i => bits_ack_upper k i hk) j

theorem bits_ack_upper_two (r j : ℕ) (hr : 4 ≤ r) :
    bits r (start r+j) ≤ ack (r+2) (j+2) := by
  obtain ⟨k,hk,rfl⟩ : ∃ k, 3 ≤ k ∧ r = k+1 := ⟨r-1, by omega, by omega⟩
  have h := AckUpperProof.lift_rank k 0 (AckUpperProof.seed k 0 (by omega) (by omega))
    (fun i => bits_ack_upper k i (by omega)) j
  rw [Nat.zero_add] at h
  exact h

#print axioms bits_ack_upper
#print axioms bits_ack_upper_three
#print axioms bits_ack_upper_two
end Hierarchy
