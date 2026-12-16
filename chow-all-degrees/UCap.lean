import DInner

/-! A single numerical bound on the exponent of an outer update.
The estimates here are intentionally loose. The outer comparison
uses a bounded number of extra iterations to absorb the entire cost. -/
namespace Chow.Deg

theorem cap_outer {r a b u v : ℕ}
    (ha : a ≤ 3000 * 2^((r+1+1000)^3)) (hb : b ≤ 3000 * 2^((r+1+1000)^3))
    (hpay : u + v ≤ cutoff (r+1) + 6*a*(r+1+1000)^3 + 10000) :
    u + v + b + Hierarchy.start (r-1) + 1000 ≤ 2^((r+1000)^100) := by
  let n := (r+1+1000)^3
  have hn : r+1+1000 ≤ n := Nat.le_self_pow (by decide) _
  have hx : n < 2^n := Nat.lt_two_pow_self
  have hxx : 2^n ≤ 2^n * 2^n := Nat.le_mul_of_pos_right _ (by positivity)
  have han : a*n ≤ 3000 * (2^n * 2^n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul ha hx.le
  have hxn : 2^n * n ≤ 2^n * 2^n := Nat.mul_le_mul_left _ hx.le
  have hfinal : 27 + (n+n) ≤ (r+1000)^100 := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 100))
    unfold n
    linarith only [Nat.zero_le (r^4), Nat.zero_le (r^3), Nat.zero_le (r^2), Nat.zero_le r]
  apply le_trans _ (Nat.pow_le_pow_right (by decide) hfinal)
  rw [pow_add, pow_add]
  unfold cutoff Hierarchy.start at hpay
  unfold Hierarchy.start
  change b ≤ 3000 * 2^n at hb
  rw [Nat.mul_assoc 3000, Nat.mul_assoc 6] at hpay
  change u + v ≤ 2^25 + 100*(r+1) + (65536 + 3*(r+1+1)) + 3000 * (2^n*n)
     + 1000 + 6 * (a*n) + 10000 at hpay
  omega

end Chow.Deg

