import GainPair
import GainRisk
import GainSwitch

namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
variable {L W k l : ℕ} {R T F : Fn ι} {a f p : I → Fn ι} {φ : ℤ → ℝ}

theorem gain_gap (hl : 1 ≤ l) (hlL : l ≤ L) (hw : L ≤ W) (hk : W ≤ k)
    (htk : (64*cost*harm (2*W))^2 * W ≤ (1/128:ℝ)^2 * k)
    (hs : Smooth W k φ) (hr : Sample (2*k+W) R) (hT : Sample (2*k+W) T)
    (fam : Family L W F a f p) (dr : Ready L W R f p) (dt : Ready L W T f p)
    (hg : Gain (k-W+1) l a f) (orient : R = Q ι ∨ T = Q ι) :
    |gap φ R T F (fun x => 1-F x)| ≤ (1/2:ℝ)^l * (6*(1/128)) + 2 * Real.exp (-198*(L:ℝ)) := by
  let g : Fn ι := fun x => 1-F x
  have gb (x) : g x = 0 ∨ g x = 1 := by
    rcases fam.boolean x with h|h <;> simp [g,h]
  have hc : |comm φ R T g a p| ≤ (1/2:ℝ)^l * (6*(1/128)) := by
    rw [expand_high hs R T g a p fam.low hk]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_pairs (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num) W) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    by_cases h : 0 < i+j
    · simp only [if_pos h]
      have hij : i+j ≤ 2*W := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        omega
      exact gain_pair hl hlL hw hk htk hs hr hT fam dr hg (by omega) orient h hij
    · simp [h]
  have e := gap_comm hs hr.nn hr.total hT.nn hT.total hr.moments hT.moments
    fam.bit gb fam.partition fam.hit fam.miss dr.approx dt.approx
  have b : (Fintype.card I : ℝ) * (2 * Real.exp (-200*(L:ℝ))) ≤
      2 * Real.exp (-198*(L:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right fam.card (by positivity : 0 ≤ 2 *
      Real.exp (-200*(L:ℝ)))).trans
    rw [mul_left_comm, ← Real.exp_add, show 2*(L:ℝ) + -200*L = -198*L by ring]
  change |gap φ R T F g| ≤ _
  rw [← add_sub_cancel_right (gap φ R T F g) (comm φ R T g a p)]
  exact (abs_sub _ _).trans ((add_le_add (e.trans b) hc).trans_eq (add_comm _ _))

/-- Selection at the original input remains fixed when shifting the child. -/
theorem gain_transfer [LinearOrder I] (hl : 1 ≤ l) (hlL : l ≤ L)
    (hw : L ≤ W) (hk : W ≤ k) (hj : 2^32*W*l ≤ k-W+1)
    (htk : (64*cost*harm (2*W))^2 * W ≤ (1/128:ℝ)^2 * k)
    (hr : Sample (2*k+W) R) (fam : Family L W F a f p) (hfirst : FirstPick a f)
    (dr : Ready L W R f p) (dt : Ready L W (Q ι) f p) :
    |(∑ x, R x * F x) - ∑ x, Q ι x * F x| ≤
      12*((1/2:ℝ)^l / 32) + 4 * Real.exp (-198*(L:ℝ)) := by
  have hg : Gain (k-W+1) l a f := by
    refine chosen_gain hl hlL hw hj fam ?_
    intro v
    refine chosen_risk (hl.trans hlL) hw fam v (1024*l) ?_
    intro x S he hev
    exact chosen_switch (by omega) fam.bit fam.child hfirst v x S he hev _
  obtain ⟨φ, hs⟩ := smooth_exists W k ((hl.trans hlL).trans hw) hk
  have ht := fair_sample ι (2*k+W)
  rw [← gap_diff hs hr.moments ht.moments]
  apply (abs_sub _ _).trans
  refine (add_le_add (gain_gap hl hlL hw hk htk hs hr ht fam dr dt hg (.inr rfl))
    (gain_gap hl hlL hw hk htk hs ht hr fam dt dr hg (.inl rfl))).trans ?_
  linarith only [show (0:ℝ) ≤ (1/2:ℝ)^l by positivity]

#print axioms gain_transfer
end
end CircuitTransfer
