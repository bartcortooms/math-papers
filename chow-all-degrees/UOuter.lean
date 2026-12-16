import DOuter

/-! A fixed starting offset for every degree. Two hierarchy updates cover
the initial reserve, and the final conversion to mass uses three more. -/
namespace Chow.Deg
open Hierarchy

namespace OuterProof

private theorem next_exp (k u : ℕ) (hk : 1 ≤ k) (hu : start (k+1) ≤ u) :
    2^(bits (k+1) u) ≤ bits (k+1) (u+1) := by
  have h := bits_growth (k+1) u hu
  rw [bits_step k u hu]
  exact bits_large_from k hk _ (by unfold start at *; omega)

private theorem warm_up (k : ℕ) (hk : 1 ≤ k) :
    2^(2^(bits (k+1) (start (k+1)))) ≤ bits (k+1) (start (k+1)+2) := by
  have h₁ := next_exp k _ hk le_rfl
  have h₂ := next_exp k (start (k+1)+1) hk (Nat.le_succ _)
  exact (Nat.pow_le_pow_right (by decide) h₁).trans h₂

private theorem seed_exp (k : ℕ) (hk : 1 ≤ k) :
    2^(bits k (start k)) ≤ bits (k+1) (start (k+1)) := by
  rw [bits_start]
  exact bits_large_from k hk _ (bits_growth k (start k) le_rfl)

/-- The two seed iterations already absorb a fixed polynomial in the degree.
Use n near a tenth of the degree so that 100n fits in the seed exponent. -/
private theorem seed_poly (k : ℕ) (hk : 2 ≤ k) :
    2*(k+1001)^100+1 ≤ bits k (start k) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t+1+1 := ⟨k-2, by omega⟩
  let n := t/10 + 1000
  have hn : 1000 ≤ n := by unfold n; omega
  have hs : t+1+1+1001 ≤ 2^n := by
    calc
      _ ≤ 10*n := by unfold n; omega
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n (by omega)
      _ ≤ _ := square_bound _ (by omega)
  have he : 100*n+2 ≤ 4*start t := by unfold start n; omega
  have hp := Nat.pow_le_pow_left hs 100
  rw [← pow_mul, Nat.mul_comm n 100] at hp
  calc
    _ ≤ 2^(100*n+2) := by
      rw [pow_add]
      have hpos : 0 < (2:ℕ)^(100*n) := by positivity
      omega
    _ ≤ 2^(bits (t+1) (start (t+1))) :=
      Nat.pow_le_pow_right (by decide) (he.trans (bits_seed_lower t))
    _ ≤ _ := seed_exp _ (by omega)

private theorem seed_size (k : ℕ) : 2*start k ≤ (k+1001)^100 := by
  calc
    _ ≤ 1000*(k+1001) := by unfold start; omega
    _ ≤ (k+1001)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem reserve_bound (k c : ℕ) (hk : 1 ≤ k)
    (hc : c ≤ 2^((k+1001)^100)) :
    reserve k c (2^(2^((k+1001)^100))) ≤ bits (k+1) (start (k+1)+2) := by
  let p := (k+1001)^100
  have hpos : 0 < (2:ℕ)^p := by positivity
  have hcost : 2^p*(c+1) ≤ 2^(2*p+1) := by
    change c ≤ 2^p at hc
    rw [show 2*p+1 = p+(p+1) by omega, pow_add, pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans _ (warm_up k hk)
  unfold reserve
  split
  · have hs : 2*p+1 ≤ bits (k+1) (start (k+1)) := by
      apply le_trans _ (seed_poly (k+1) (by omega))
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : k+1001 ≤ k+1+1001) _)) _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (hcost.trans (Nat.pow_le_pow_right (by decide) hs))
  · rename_i hne
    have hs : 2*p+1 ≤ bits k (start k) := seed_poly k (by omega)
    have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (seed_exp k hk)
    apply Nat.pow_le_pow_right (by decide)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (hcost.trans hh)

theorem uniform_iterate (k c : ℕ) (hk : 1 ≤ k) (hc : 10 ≤ c)
    (hb : c ≤ 2^((k+1001)^100)) (step : OuterStep (k+1) c) :
    ∀ j : ℕ, AtMass (k+1+1) j (bits (k+1) (j+(start (k+1)+2)) / 2) := by
  let p := (k+1001)^100
  have hu : 2*start k ≤ 2^(2^p) :=
    (seed_size k).trans ((Nat.lt_two_pow_self (n := p)).le.trans
      (Nat.lt_two_pow_self (n := 2^p)).le)
  exact iterate_at k c _ _ hk hc step (Nat.le_add_right _ _) hu
    (Nat.pow_le_pow_right (by decide) hb) (reserve_bound k c hk hb)

end OuterProof

theorem uniform_outer_five
    (h : ∀ r : ℕ, 2 ≤ r → ∃ c ≥ 10, c ≤ 2^((r+1000)^100) ∧ OuterStep r c)
    (r L : ℕ) (hr : 2 ≤ r) :
    AtMass (r+1) (L+3) (Hierarchy.bits r (Hierarchy.start r + L + 5) / 2) := by
  obtain ⟨k,hk,rfl⟩ : ∃ k, 1 ≤ k ∧ r = k+1 := ⟨r-1, by omega, by omega⟩
  obtain ⟨c,hc,hb,hs⟩ := h (k+1) hr
  rw [show start (k+1)+L+5 = L+3+(start (k+1)+2) by omega]
  exact OuterProof.uniform_iterate k c hk hc hb hs (L+3)

theorem uniform_outer :
    (∀ r : ℕ, 2 ≤ r → ∃ c ≥ 10, c ≤ 2^((r+1000)^100) ∧ OuterStep r c) →
    ∃ C : ℕ, ∀ r L : ℕ, 2 ≤ r →
      AtMass (r+1) (L+3) (Hierarchy.bits r (Hierarchy.start r + L + C) / 2) :=
  fun h => ⟨5, uniform_outer_five h⟩

#print axioms uniform_outer_five
#print axioms uniform_outer
end Chow.Deg
