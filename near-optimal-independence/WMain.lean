import WBound
import WScale
import WGrid
import WAux
import WPoint
import WFinish

/-! The simultaneous derivative lemma, including an explicit family of constants. -/
namespace Witness
open Finset

/-- Two-stage thinning allows the tree depth and free probability in hypothesis 3
to be chosen independently of the final restriction scale ητ. -/
theorem simultaneous {α η τ : ℝ} (ha : 0 ≤ α) (he : 0 < η) (he1 : 2*η ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hat : α*τ ≤ Real.exp (-11)) (het : η*τ ≤ Real.exp (-11)) :
    Simultaneous α η (20736 / (η*τ)) := by
  intro ι I _ _ _ _ L W P f g hl hw hN hP htotal hm hf hg ha' hj he' a b hr
  by_cases hrw : a+b ≤ 2*W
  · have eq : (-11:ℝ) = -(10+1) := by norm_num
    rw [eq] at hat het
    obtain ⟨hd, hu, hc, hthin⟩ := scale hl hw hr hrw ha he he1 ht ht1 hat het
    obtain ⟨G⟩ := grid_exists W
    have H := finish_energy G a b hr hd.le P hP g
      (fun i x => point_energy post_exists G a b hd.le hu (g i) (hg i) x
        (fun k _ => aux_bound G k a hd.le hu (g i) x))
      (fun _ hk => selected G hk hr hd.le hu hc hthin hN hP htotal hm f g hf hg ha' hj he')
    have hW : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
    have hR : (0:ℝ) < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 0 < a+b from hr)
    apply le_of_mul_le_mul_left _ (pow_pos hd (a+2*b))
    refine H.trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp
  · have hz (x : Bits ι) (i : I) := beyond a b (lt_of_not_ge hrw) (g i) (hg i) x
    simp_rw [hz]
    simp only [sup'_const, mul_zero, sum_const_zero]
    positivity

/-- Original hypotheses and conclusion from §1, with C uniform in all data. -/
theorem main : Statement := by
  refine ⟨20736 / (Real.exp (-300)*1), by positivity,
    simultaneous (by positivity) (Real.exp_pos _) ?_ (by norm_num) le_rfl ?_ ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp 300])
  · rw [mul_one, Real.exp_le_exp]; norm_num
  · rw [mul_one, Real.exp_le_exp]; norm_num

/-- Depth L, free probability through L/W. -/
theorem practical : Simultaneous 1 (1/2) (41472 * Real.exp 11) := by
  have eq : (41472:ℝ) * Real.exp 11 = 20736 / ((1/2)*Real.exp (-11)) := by
    rw [Real.exp_neg]
    have h := Real.exp_pos 11
    field_simp
    ring
  rw [eq]
  intro ι I _ _ _ _ L W P f g
  exact simultaneous (α := 1) (η := 1/2) (τ := Real.exp (-11))
    (by norm_num) (by norm_num) (by norm_num) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) (by rw [one_mul])
    (mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)) L W P f g

/-- Keep any smaller endpoint and allow depth L. -/
theorem depth_L {η : ℝ} (he : 0 < η) (he1 : 2*η ≤ 1) :
    Simultaneous 1 η (20736 / (η * Real.exp (-11))) := by
  exact simultaneous (by norm_num) he he1 (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) (by rw [one_mul])
    (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith))

/-- Allows a constant first-stage restriction probability in the circuit
argument of §6 without an exponential loss in the depth threshold. -/
theorem circuit_scale :
    Simultaneous 210 (1/2) (20736 / ((1/2) * (Real.exp (-11) / 210))) := by
  have h := Real.exp_pos (-11)
  have hu : Real.exp (-11) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  intro ι I _ _ _ _ L W P f g
  exact simultaneous (α := 210) (η := 1/2) (τ := Real.exp (-11) / 210)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by linarith) (by linarith) L W P f g

#print axioms simultaneous
#print axioms main
#print axioms practical
#print axioms depth_L
#print axioms circuit_scale

end Witness
