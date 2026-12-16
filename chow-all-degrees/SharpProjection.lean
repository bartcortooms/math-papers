import SharpProjTails
import ChowBridge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A score from the column span is controlled by the norm of the scores
on any orthonormal basis of that span. In these coordinates the vector
satisfies the joint exponential moment bound used in the discrete tilt. -/
namespace Chow.Sharp
noncomputable section
open Finset
open scoped Classical
namespace Proj
variable {ι : Type} [Fintype ι] {d : ℕ}

private lemma ambient (v : EuclideanSpace ℝ ι) : energy v.ofLp = ‖v‖^2 := by
  simp only [energy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

variable {U : Submodule ℝ (EuclideanSpace ℝ ι)}

private lemma expansion (e : OrthonormalBasis (Fin d) ℝ U) (t : Row d) (x : Cube ι) :
    lin (∑ j, t j • e j : U).val.ofLp x = ∑ j, t j * lin (e j).val.ofLp x := by
  simp only [lin, Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private lemma coordinates [DecidableEq ι] (e : OrthonormalBasis (Fin d) ℝ U) (t : Row d) :
    avg (fun x => Real.exp (∑ j, t j * lin (e j).val.ofLp x)) ≤ Real.exp (energy t / 2) := by
  let v : U := e.repr.symm (WithLp.toLp 2 t)
  have he : energy v.val.ofLp = energy t := by
    rw [ambient]
    change ‖e.repr.symm (WithLp.toLp 2 t)‖^2 = _
    rw [LinearIsometryEquiv.norm_map, ← ambient]
  have hh (x : Cube ι) : ∑ j, t j * lin (e j).val.ofLp x = lin v.val.ofLp x := by
    rw [← expansion, show (∑ j, t j • e j : U) = v from e.sum_repr_symm (WithLp.toLp 2 t)]
  simp_rw [hh]
  rw [← he]
  exact mgf _

private lemma projection (e : OrthonormalBasis (Fin d) ℝ U) (v : U) (x : Cube ι) :
    (lin v.val.ofLp x)^2 ≤ energy v.val.ofLp * energy (fun j => lin (e j).val.ofLp x) := by
  have he : energy (e.repr v).ofLp = energy v.val.ofLp := by
    rw [ambient, ambient, LinearIsometryEquiv.norm_map]
    rfl
  have hh := expansion e (e.repr v).ofLp x
  rw [show (∑ j, (e.repr v).ofLp j • e j : U) = v from e.sum_repr v] at hh
  rw [hh, ← he]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

private def col (B : Matrix ι (Fin d) ℤ) (j : Fin d) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => (B i j : ℝ))

private lemma lift_mem (B : Matrix ι (Fin d) ℤ) (v : Row d) :
    WithLp.toLp 2 (liftW B v) ∈ Submodule.span ℝ (Set.range (col B)) := by
  have h : WithLp.toLp 2 (liftW B v) = ∑ j, v j • col B j := by
    apply (WithLp.ofLp_injective 2)
    funext i
    simp only [col, WithLp.ofLp_sum, WithLp.ofLp_smul, sum_apply,
      Pi.smul_apply, smul_eq_mul, liftW]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

end Proj

open Proj in
theorem small_projection : SmallProjection := by
  intro ι _ _ L d B hL hd _
  let U := Submodule.span ℝ (Set.range (col B))
  let e := stdOrthonormalBasis ℝ U
  have hr : Module.finrank ℝ U ≤ L := by
    have h : Module.finrank ℝ U ≤ Fintype.card (Fin d) := finrank_range_le_card (col B)
    rw [Fintype.card_fin] at h
    exact h.trans hd
  refine tail L hL hr (fun x j => lin (e j).val.ofLp x) (coordinates e) _ ?_
  rintro x ⟨v,hv⟩
  rw [← lin_liftW] at hv
  have hp : (lin (liftW B v) x)^2 ≤ energy (liftW B v) *
      energy (fun j => lin (e j).val.ofLp x) :=
    projection e ⟨WithLp.toLp 2 (liftW B v), lift_mem B v⟩ x
  by_contra! h
  have hn : 0 ≤ energy (liftW B v) := sum_nonneg fun _ _ => sq_nonneg _
  exact (not_le_of_gt hv) (hp.trans ((mul_le_mul_of_nonneg_left h hn).trans_eq (mul_comm _ _)))

#print axioms small_projection
end
end Chow.Sharp
