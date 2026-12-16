import DOuterBound

/-! Iterating the outer mass increment. The final division by two
reserves the cost of the norm of the polynomial test. -/
namespace Chow.Deg
noncomputable section
open Finset

namespace OuterProof

private theorem base (d b : ℕ) : AtMass d 0 b := by
  intro ι _ _ p w _ hw hm
  have h : avg w ≤ 1 := by
    rw [avg, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _x : Cube ι, (1:ℝ) := sum_le_sum fun x _ => (hw x).2
      _ = _ := by simp
  have hb : budget 0 = 2 := by norm_num [budget, err]
  rw [hb] at hm
  linarith

private theorem mass_mono (d j : ℕ) {b b' : ℕ} (h : b ≤ b') :
    AtMass d j b → AtMass d j b' := by
  intro test ι _ _ p w hp hw hm
  obtain ⟨T, ht, h₁, h₂⟩ := test ι p w hp hw hm
  refine ⟨T, ht, h₁.trans ?_, le_trans ?_ h₂⟩
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 h)
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

open Hierarchy in
theorem iterate_at (k c m u₀ : ℕ) (hk : 1 ≤ k) (hc : 10 ≤ c)
    (step : OuterStep (k+1) c) (hm : start (k+1) ≤ m)
    (hu₀ : 2*start k ≤ u₀) (huc₀ : 2^c ≤ u₀)
    (hinit : reserve k c u₀ ≤ bits (k+1) m) :
    ∀ j : ℕ, AtMass (k+1+1) j (bits (k+1) (j+m) / 2) := by
  have hn : c+1 ≤ u₀ := Nat.lt_two_pow_self.trans_le huc₀
  have hrun (j : ℕ) : ∃ u : ℕ, u₀ ≤ u ∧ 2^(c*(j+1)) ≤ u ∧ AtMass (k+1+1) j u ∧
      reserve k c u ≤ bits (k+1) (j+m) := by
    induction j with
    | zero =>
      refine ⟨u₀, le_rfl, ?_, base _ _, ?_⟩
      · rw [Nat.mul_one]
        exact huc₀
      · rw [Nat.zero_add]
        exact hinit
    | succ j ih =>
      obtain ⟨u,hu,hj,ht,hb⟩ := ih
      have huc : 2^c ≤ u := huc₀.trans hu
      obtain ⟨hnext,hreserve⟩ := compare_at k c hk hc u (hu₀.trans hu) (hn.trans hu)
      refine ⟨nextCost (k+1) c u, ?_, ?_, step j u hj ht, ?_⟩
      · exact hu.trans ((Nat.lt_two_pow_self (n := u)).le.trans hnext)
      · rw [Nat.mul_succ c (j+1), pow_add]
        have hs := square_bound u (by omega)
        rw [sq] at hs
        exact (Nat.mul_le_mul hj huc).trans (hs.trans hnext)
      · have hsm : start (k+1) ≤ j+m := hm.trans (Nat.le_add_left _ _)
        rw [show j+1+m = j+m+1 by omega, bits_step k _ hsm]
        exact hreserve.trans (bits_mono k hb)
  intro j
  obtain ⟨u,hu,_,ht,hb⟩ := hrun j
  have h := (double_reserve k c u hc (hn.trans hu)).trans hb
  exact mass_mono _ _ (by omega) ht

open Hierarchy in
private theorem iterate (k c : ℕ) (hk : 1 ≤ k) (hc : 10 ≤ c)
    (step : OuterStep (k+1) c) :
    ∃ m : ℕ, ∀ j : ℕ, AtMass (k+1+1) j (bits (k+1) (j+m) / 2) := by
  let u₀ := 2*start k + 2^c
  let m := start (k+1) + reserve k c u₀
  have hm : start (k+1) ≤ m := Nat.le_add_right _ _
  refine ⟨m, iterate_at k c m u₀ hk hc step hm (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) ?_⟩
  have h := bits_growth _ _ hm
  have hr : reserve k c u₀ ≤ m := Nat.le_add_left _ _
  omega

end OuterProof

theorem outer : Outer := by
  intro improves r hr
  obtain ⟨k,hk,rfl⟩ : ∃ k, 1 ≤ k ∧ r = k+1 := ⟨r-1, by omega, by omega⟩
  obtain ⟨c,hc,hs⟩ := improves (k+1) hr
  obtain ⟨m,hm⟩ := OuterProof.iterate k c hk hc hs
  refine ⟨3+m, 0, fun L _ => ?_⟩
  rw [← Nat.add_assoc]
  exact hm (L+3)

#print axioms outer
end
end Chow.Deg
