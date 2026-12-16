import DGrowth

/-! Four hierarchy steps absorb a single recursive update. The first
two dominate the argument, the third applies the preceding function,
and the fourth absorbs the multiplicative and additive constants. -/
namespace Chow.Deg
open Hierarchy
namespace IterateProof

private theorem sq_pow (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith

private theorem update (t a b B D x : ℕ)
    (hbig : ∀ u, B ≤ u → 2^u ≤ bits t u)
    (hst : start (t+1) ≤ B) (hb : 10 ≤ B) (hab : a*b ≤ B)
    (hx : B ≤ x) (hd : D ≤ bits (t+1) x) :
    4 * bits t ((2^(a*D))^b) + 4 ≤ bits (t+1) (x+4) := by
  let T := bits (t+1)
  have hlo (u : ℕ) (hu : x ≤ u) : B ≤ T u := by
    refine le_trans ?_ (bits_growth (t+1) u (by omega))
    omega
  have hexp (u : ℕ) (hu : x ≤ u) : 2^(T u) ≤ T (u+1) := by
    unfold T
    rw [bits_step t u (by omega)]
    exact hbig _ (hlo u hu)
  have hs (u : ℕ) (hu : x ≤ u) : (T u)^2 ≤ T (u+1) :=
    (sq_pow _ (by have := hlo u hu; omega)).trans (hexp u hu)
  have harg : (2^(a*D))^b ≤ T (x+2) := by
    rw [← pow_mul]
    refine le_trans (b := 2^(T (x+1))) ?_ (hexp (x+1) (by omega))
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul (hab.trans (hlo x le_rfl)) hd).trans
      (by rw [← sq]; exact hs x le_rfl)
  have hcost : bits t ((2^(a*D))^b) ≤ T (x+3) := by
    change _ ≤ bits (t+1) (x+2+1)
    rw [bits_step t (x+2) (by omega)]
    exact bits_mono t harg
  have hm := hlo (x+3) (by omega)
  refine le_trans ?_ (hs (x+3) (by omega))
  linarith only [hm,hb,hcost, Nat.mul_le_mul_left (T (x+3)) (hb.trans hm)]

private theorem length (B d : ℕ) (hb : 10 ≤ B) (hd : 1 ≤ d) :
    B + 4 * ((B+1)^d + 1) ≤ B^(2*d+1) := by
  have hp : (B+1)^d ≤ B^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hl : B ≤ B^(2*d) := by
    refine le_trans (b := B^1) (by rw [pow_one]) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  linarith only [hb,hp,hl,Nat.mul_le_mul_left (B^(2*d)) hb]

end IterateProof

theorem iterate_bound : IterateBound := by
  intro t a b d ht ha hb hd
  let U := 2^25 + 100*t
  have hU (u : ℕ) (hu : U ≤ u) := bits_large_at t ht u hu
  refine ⟨2*d+1,by omega,le_rfl,U + start (t+1) + a*b + 10,le_rfl,?_⟩
  intro B hB h
  have hbig (u) (hu : B ≤ u) : 2^u ≤ bits t u := hU _ (by omega)
  have hst : start (t+1) ≤ B := by omega
  constructor
  · intro D hD
    have hu : D ≤ a*D*b := by
      exact (Nat.le_mul_of_pos_left D ha).trans (Nat.le_mul_of_pos_right _ hb)
    have harg : D ≤ (2^(a*D))^b := by
      rw [← pow_mul]
      exact hu.trans (Nat.lt_two_pow_self (n := a*D*b)).le
    exact harg.trans ((Nat.lt_two_pow_self (n := (2^(a*D))^b)).le.trans
      (hbig _ (hD.trans harg)))
  · have hi (i : ℕ) : (step h)^[i] (B+3) ≤ bits (t+1) (B + 4*i) := by
      induction i with
      | zero =>
        rw [Function.iterate_zero_apply,Nat.mul_zero,Nat.add_zero]
        exact le_trans (by omega) (bits_growth (t+1) B hst)
      | succ i ih =>
        rw [Function.iterate_succ_apply',Nat.mul_succ,← Nat.add_assoc]
        exact IterateProof.update t a b B _ _ hbig hst (by omega) (by omega) (by omega) ih
    exact (hi ((B+1)^d+1)).trans (bits_mono _ (IterateProof.length B d (by omega) hd))

#print axioms iterate_bound
end Chow.Deg
