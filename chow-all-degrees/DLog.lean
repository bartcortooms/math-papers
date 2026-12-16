import DRecTarget

/-! The binary logarithm of the last-degree recurrence stays below
a quadratic in the initial logarithm and the number of steps. -/
namespace Chow.Deg
namespace LogProof

private theorem update (a n B D : ℕ) (hn : 1 ≤ n) (hb : B ≤ 2^n)
    (hd : D ≤ 2^((a+8)*n^2)) :
    step (expcost a B) D ≤ 2^((a+8)*(n+1)^2) := by
  let C := a + 8
  have hc : 1 ≤ C := by unfold C; omega
  have hlog : Nat.log 2 D ≤ C*n^2 := by
    refine le_trans (Nat.log_mono_right (b := 2) hd) ?_
    rw [Nat.log_pow (by decide : 1 < 2)]
  have he : Nat.log 2 D + 1 ≤ 2^(C+n*2) := by
    rw [pow_add,pow_mul]
    have hC : C+1 ≤ 2^C := Nat.lt_two_pow_self
    have hu : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    calc
      _ ≤ (C+1)*n^2 := by rw [Nat.add_mul,one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul hC (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le _)
  let e := n*a + C*n^2 + (C+n*2)
  have hcost : expcost a B D ≤ 2^e := by
    unfold expcost e
    rw [pow_add,pow_add,pow_mul (2:ℕ) n a]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) hd) he
  have hstep : step (expcost a B) D ≤ 2^(3+e) := by
    have hpos : 0 < (2:ℕ)^e := by positivity
    rw [step,pow_add]
    omega
  refine hstep.trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold e C
  linarith only [hn,Nat.zero_le (a*n)]

private theorem iterate (a B : ℕ) (hb : 1000 ≤ B) (i : ℕ) :
    (step (expcost a B))^[i] (B+3) ≤ 2^((a+8)*(Nat.log 2 B + i + 1)^2) := by
  have hlog : B ≤ 2^(Nat.log 2 B + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,Nat.add_zero]
    let n := Nat.log 2 B + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    have he : n+1 ≤ (a+8)*n^2 := by
      have hh : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hn
      linarith only [hh,hn,Nat.zero_le (a*n^2)]
    refine le_trans (b := 2^(n+1)) ?_ (Nat.pow_le_pow_right (by decide) he)
    rw [pow_succ]
    unfold n
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact update a (Nat.log 2 B + i + 1) B _ (Nat.succ_pos _)
      (hlog.trans (Nat.pow_le_pow_right (by decide) (by omega))) ih

private theorem absorb (C n : ℕ) (hn : 2 ≤ n) : C*(n+1)^2 ≤ n^(4*C+2) := by
  have hm : 4*C ≤ n^(4*C) := (Nat.lt_two_pow_self (n := 4*C)).le.trans
    (Nat.pow_le_pow_left hn _)
  calc
    _ ≤ C*(2*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4*C)*n^2 := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hm

end LogProof

theorem log_bound : LogBound := by
  intro a _
  refine ⟨4*(a+8)+2, by omega, le_rfl, ?_⟩
  intro B k hb
  have hh : 0 < Nat.log 2 B := Nat.log_pos (by decide) (by omega)
  exact (LogProof.iterate a B hb (k+1)).trans
    (Nat.pow_le_pow_right (by decide) (LogProof.absorb _ (Nat.log 2 B+k+1) (by omega)))

#print axioms log_bound
end Chow.Deg
