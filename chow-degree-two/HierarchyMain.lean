import HierarchyStep
import HierarchyLinear
import HierarchyIterate

/-! Composition, iteration and all conclusions in the public vocabulary. -/
namespace Hierarchy
noncomputable section
open Switch

private theorem combine {d L k N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p D R : Cube ι → ℝ} (hp : Homogeneous (d+1) p) (hal : Aligned p D)
    (hrs : Residual (d+1) D R) (hr : ∀ x, |R x| ≤ eps k / 2)
    (hfresh : Witness d k N)
    (hmass : eps L ≤ avg (fun x => |D x|)/2 + eps k/4) : Witness (d+1) L N := by
  obtain ⟨κ, _, _, h, U, V, hh, hu, hv, hmassU, herr⟩ := hfresh
  let a := avg (fun y => |U y|)
  have hp' : 0 < eps k := by unfold eps; positivity
  have ha : 0 < a := hp'.trans_le hmassU
  have hr' (x : Cube ι) : |R x| ≤ a / 2 :=
    (hr x).trans (div_le_div_of_nonneg_right hmassU (by norm_num))
  obtain ⟨M, hM⟩ := compatible hal hu ha hr'
  refine ⟨Inputs ι κ, inferInstance, inferInstance, combined p h M, discrepancy D R U a,
    errorPart ι V, hom_combined M hp hh, hM, new_residual hrs hv rfl ha, ?_, error_bound herr⟩
  rw [mass _ _ _ ha hr']
  linarith only [hmass, hmassU]

theorem amplify : Amplify := by
  intro d k N hfresh
  let z : Cube Unit → ℝ := fun _ => 0
  have h0 : Aligned z z := by simp [z, Aligned]
  have hz : Residual (d+1) z z := by simp [z, Residual, moment, avg]
  apply combine Homogeneous.zero h0 hz _ hfresh
  · rw [show (fun x => |z x|) = fun _ => (0:ℝ) from by ext; simp [z], avg_const]
    unfold eps
    rw [pow_add]
    ring_nf
    exact le_rfl
  · intro x
    simp only [z, abs_zero, eps]
    positivity

theorem compose : Compose := by
  intro d L k N hold hfresh
  obtain ⟨ι, _, _, p, D, R, hp, hal, hrs, hmass, hr⟩ := hold
  refine combine hp hal hrs hr hfresh ?_
  have h : eps (L+1) = eps L / 2 := by rw [eps, eps, pow_succ, div_div]
  rw [h]
  have he : 0 < eps k := by unfold eps; positivity
  linarith only [hmass, he]

theorem all_degrees : AllDegrees := run linear amplify compose conclude

theorem quadratic : Quadratic := all_degrees 1

theorem no_quasipolynomial : NoQuasipolynomial := no_quasi all_degrees

#print axioms Hierarchy.all_degrees
#print axioms Hierarchy.quadratic
#print axioms Hierarchy.no_quasipolynomial

end
end Hierarchy
