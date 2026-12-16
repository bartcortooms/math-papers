import DGrowth

/-! Comparison of one outer update with one hierarchy update. -/
namespace Chow.Deg.OuterProof
open Hierarchy

theorem square_bound (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ) m]
    nlinarith

private theorem shifted_power (k c : ℕ) (hk : 2 ≤ k) (v : ℕ) (hv : 2*start k ≤ v) :
    2^((bits k v)^(c+1)) ≤ bits k (v+c+1) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 1 ≤ t ∧ k = t+1 := ⟨k-1, by omega, by omega⟩
  have hstart : 4 ≤ start (t+1) := by unfold start; omega
  have hmono : start t ≤ start (t+1) := by unfold start; omega
  have hv' : start (t+1) ≤ v := by omega
  have hs (u : ℕ) (hu : v ≤ u) :
      2^(bits (t+1) u) ≤ bits (t+1) (u+1) := by
    rw [bits_step t u (hv'.trans hu)]
    have h := bits_growth _ _ (hv'.trans hu)
    exact bits_large_from t ht _ (by omega)
  have hp (n : ℕ) : (bits (t+1) v)^(n+1) ≤ bits (t+1) (v+n) := by
    induction n with
    | zero => exact (pow_one (bits (t+1) v)).le
    | succ n ih =>
      have h := bits_growth _ _ (show start (t+1) ≤ v+n by omega)
      rw [pow_succ _ (n+1), ← Nat.add_assoc]
      calc
        _ ≤ (bits (t+1) (v+n))^2 := by
          rw [sq]
          exact Nat.mul_le_mul ih (bits_mono _ (by omega))
        _ ≤ 2^(bits (t+1) (v+n)) := square_bound _ (by omega)
        _ ≤ _ := hs _ (by omega)
  exact (Nat.pow_le_pow_right (by decide) (hp c)).trans (hs _ (by omega))

/-- In degree three a power of the cost suffices. For higher degrees
reserve an exponential as well, to cover the next argument. -/
def reserve (k c u : ℕ) : ℕ :=
  if k = 1 then u^(c+1) else 2^(u^(c+1))

private theorem pow_cost (c u : ℕ) (hc : 10 ≤ c) (hu : c+1 ≤ u) :
    u ≤ u^c ∧ 2*u ≤ u^(c+1) := by
  have hp : u ≤ u^c := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0 < u by omega) (show 1 ≤ c by omega)
  refine ⟨hp, ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (by omega)

theorem double_reserve (k c u : ℕ) (hc : 10 ≤ c) (hu : c+1 ≤ u) :
    2*u ≤ reserve k c u := by
  have h := (pow_cost c u hc hu).2
  unfold reserve
  split
  · exact h
  · exact h.trans (Nat.lt_two_pow_self (n := u^(c+1))).le

theorem compare_at (k c : ℕ) (hk : 1 ≤ k) (hc : 10 ≤ c)
    (u : ℕ) (hu : 2*start k ≤ u) (huc : c+1 ≤ u) :
    2^u ≤ nextCost (k+1) c u ∧
    reserve k c (nextCost (k+1) c u) ≤ bits k (reserve k c u) := by
  by_cases hk' : k = 1
  · obtain ⟨hp, hq⟩ := pow_cost c u hc huc
    rw [nextCost, if_pos (by omega), reserve, if_pos hk', reserve, if_pos hk']
    refine ⟨Nat.pow_le_pow_right (by decide) hp, ?_⟩
    rw [← pow_mul]
    apply le_trans _ (bits_large_from k hk (u^(c+1)) (by omega))
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hp, _⟩ := pow_cost c u hc huc
  let v := 2^(u^c)
  have hv : u ≤ v := hp.trans (Nat.lt_two_pow_self (n := u^c)).le
  have hg := bits_growth k v (by omega)
  rw [nextCost, if_neg (by omega), Nat.add_sub_cancel, reserve, if_neg hk', reserve, if_neg hk']
  refine ⟨(Nat.pow_le_pow_right (by decide) hp).trans ?_, ?_⟩
  · change v ≤ bits k v
    omega
  apply (shifted_power k c (by omega) v (by omega)).trans
  apply bits_mono
  have hb : u^c + 1 ≤ u^(c+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (u^c) (show 2 ≤ u by omega)
    omega
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [pow_succ] at ht
  change v * 2 ≤ _ at ht
  omega

theorem compare (k c : ℕ) (hk : 1 ≤ k) (hc : 10 ≤ c) :
    ∃ N : ℕ, c+1 ≤ N ∧ ∀ u : ℕ, N ≤ u →
      2^u ≤ nextCost (k+1) c u ∧
      reserve k c (nextCost (k+1) c u) ≤ bits k (reserve k c u) :=
  ⟨2*start k + c + 1, by omega, fun u hu =>
    compare_at k c hk hc u (by omega) (by omega)⟩

end Chow.Deg.OuterProof
