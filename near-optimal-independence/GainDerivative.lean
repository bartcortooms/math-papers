import GainEnergy
import GainFirst
import GainGrid
import GainSpec

/-! The selected derivative estimate gains an exponential factor once
the affected high frequencies have been retained. The squared version
uses the same cost as the derivative lemma without projection. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
  {L W j l a b : ℕ} {F : Fn ι} {pick f p : I → Fn ι}

theorem projected_derivative (hl : 1 ≤ l) (hlL : l ≤ L) (hw : L ≤ W)
    (fam : Family L W F pick f p) (dr : Ready L W (Q ι) f p)
    (hg : Gain j l pick f) (hr : 1 ≤ a+b) (hrw : a+b ≤ 2*W) :
    (∑ A : Finset ι, if A.card = a then tailSq j (chosenMark pick p A b) else 0) ≤
      Real.exp (-10*(l:ℝ)) * (cost * W / ((a+b:ℕ):ℝ))^(a+2*b) := by
  have he := Real.exp_pos (-(10+1))
  have he1 : Real.exp (-(10+1)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  let τ := Real.exp (-(10+1)) / 2048
  let δ : ℝ := (1/2)*τ*((a+b:ℕ):ℝ)/W
  obtain ⟨hd, hu, hc, hthin⟩ := Witness.scale (α := 2048) (η := 1/2) (τ := τ)
    (hl.trans hlL) hw hr hrw (by norm_num) (by norm_num) (by norm_num)
    (by unfold τ; positivity) ((div_le_self he.le (by norm_num)).trans he1) (by unfold τ; linarith)
    ((mul_le_of_le_one_left (by unfold τ; positivity) (by norm_num)).trans (div_le_self he.le (by norm_num)))
  obtain ⟨G⟩ := grid_exists W
  have sq := fair_sample ι W
  have bound := spec_energy (a := a) (b := b) (j := j) hl hr G hd.le hu
    (spec pick p) (spec_low pick p fam.low)
    (fun _ hk => spec_small hl (chosen_approx hl hlL fam dr hg) G hk hd.le hu)
    (fun _ hk => spec_grid_bound fam.bit fam.unique G hk hd.le hu
      (selected G hk hr hd.le hu hc hthin fam.card sq.nn sq.total sq.moments f p
        fam.child fam.low dr.approx dr.joint fam.restricted))
  rw [spec_sum] at bound
  have hW : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hR : (0:ℝ) < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 0 < a+b from hr)
  have hc' : δ * (cost * W / ((a+b:ℕ):ℝ)) = 20736 := by
    unfold δ τ cost
    rw [show -(10+1:ℝ) = -11 by norm_num]
    field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hd (a+2*b))
  refine bound.trans_eq ?_
  rw [mul_left_comm, ← mul_pow, hc']

#print axioms projected_derivative
end
end CircuitTransfer
