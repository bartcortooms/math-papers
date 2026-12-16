import HierarchyTarget

/-! Iterating the previous degree's precision and extracting the quadratic rate. -/

namespace Hierarchy
noncomputable section

private theorem base_growth (L : ℕ) (hL : start 0 ≤ L) : 2*L ≤ bits 0 L := by
  have hl : 16 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
  have hm := Nat.mul_le_mul_left L (show 4 ≤ Nat.log 2 L - 10 by omega)
  rw [bits]
  omega

private theorem growth_iterate (r : ℕ) (grow : ∀ L, start r ≤ L → 2*L ≤ bits r L)
    (n : ℕ) :
    start r + 8*n ≤ (bits r)^[n] (start r) ∧ 2^n ≤ (bits r)^[n] (start r) := by
  have hs : 8 ≤ start r := by unfold start; omega
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    omega
  | succ n ih =>
    have h := grow ((bits r)^[n] (start r)) (by omega)
    rw [Function.iterate_succ_apply', pow_succ]
    omega

/-- Every step of the iteration remains in the previous degree's range. -/
theorem bits_growth (r L : ℕ) (hL : start r ≤ L) : 2*L ≤ bits r L := by
  induction r generalizing L with
  | zero => exact base_growth L hL
  | succ r ih =>
    have hstart : start (r+1) = start r + 3 := by unfold start; omega
    let n := L - (start r + 2)
    have hn : L - (start r + 1) = n + 1 := by unfold n; omega
    have hn' : 1 ≤ n := by unfold n; omega
    have hval : L ≤ start r + 8*n := by unfold n at *; omega
    have hi := hval.trans (growth_iterate r ih n).1
    rw [bits, hn, Function.iterate_succ_apply']
    exact (Nat.mul_le_mul_left 2 hi).trans (ih _ (by omega))

private theorem increase_degree (amp : Amplify) (compose : Compose) (r : ℕ)
    (prev : ∀ L, start r ≤ L → Witness (r+1) L (bits r L)) (n : ℕ) :
    Witness (r+2) (start r + 2 + n) ((bits r)^[n+1] (start r)) := by
  induction n with
  | zero =>
    rw [Function.iterate_one, Nat.add_zero]
    exact amp _ _ _ (prev _ le_rfl)
  | succ n ih =>
    have hi := (growth_iterate r (bits_growth r) (n+1)).1
    have hv : start r ≤ (bits r)^[n+1] (start r) := by omega
    rw [Function.iterate_succ_apply']
    exact compose (r+1) _ _ _ ih (prev _ hv)

theorem run : Linear → Amplify → Compose → Conclude → AllDegrees := by
  intro base amp compose conclude
  have witnesses : ∀ r L, start r ≤ L → Witness (r+1) L (bits r L) := by
    intro r
    induction r with
    | zero => exact base
    | succ r ih =>
      intro L hL
      have hstart : start (r+1) = start r + 3 := by unfold start; omega
      have h := increase_degree amp compose r ih (L - (start r + 2))
      rw [show start r + 2 + (L - (start r + 2)) = L by omega,
        show L - (start r + 2) + 1 = L - (start r + 1) by omega] at h
      rw [bits]
      exact h
  exact fun r L hL => conclude _ _ _ (witnesses r L hL)

private theorem sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ) m]
    nlinarith

theorem rate : Rate := by
  intro k L₀
  let m := k + L₀ + 65540
  have hm : 65540 ≤ m := by unfold m; omega
  have hl : L₀ ≤ m := by unfold m; omega
  have hk : k+1 ≤ m := by unfold m; omega
  have hpow := Nat.lt_two_pow_self (n := m)
  have hsq := sq_le_two_pow m (by omega)
  have hmul := Nat.mul_le_mul_left m hk
  rw [Nat.mul_add, Nat.mul_one, ← sq] at hmul
  have hkey : m*k+1 ≤ 2^m - (start 0 + 1) := by unfold start; omega
  refine ⟨2^m, by omega, by unfold start; omega, ?_⟩
  calc
    (2^m)^k + 1 ≤ 2^(m*k+1) := by
      rw [← pow_mul, pow_succ]
      have hpos : 0 < 2^(m*k) := by positivity
      omega
    _ ≤ 2^(2^m - (start 0 + 1)) := Nat.pow_le_pow_right (by decide) hkey
    _ ≤ bits 1 (2^m) := by
      rw [bits]
      exact (growth_iterate 0 base_growth _).2

private theorem weaken {d L N M : ℕ} (h : Example d L N) (hm : M ≤ N) :
    Example d L M := by
  obtain ⟨ι, fi, dec, p, g, hp, hg, havg, hmom, hchow⟩ := h
  refine ⟨ι, fi, dec, p, g, hp, hg, havg, hmom, hchow.trans ?_⟩
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)) _

theorem no_quasi : AllDegrees → NoQuasipolynomial := by
  intro all k L₀
  obtain ⟨L, hl, hs, hbits⟩ := rate k L₀
  exact ⟨L, hl, weaken (all 1 L hs) hbits⟩

#print axioms run
#print axioms rate
#print axioms no_quasi

end
end Hierarchy
