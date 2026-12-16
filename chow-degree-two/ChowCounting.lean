import ChowTargets
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Data.Finset.Max

/-! A maximum determinant stack maps the given points injectively into the
quotient by three times its row lattice. -/

namespace Chow
noncomputable section
open Finset Matrix

variable {d : ℕ}

private theorem replace_row (S : Finset (Vec d)) (hS : spans S)
    (A : Matrix (Fin d) (Fin d) ℤ) (ha : A.det ≠ 0) (i : Fin d) :
    ∃ y ∈ S, (A.updateRow i y).det ≠ 0 := by
  let v : Row d := fun j => (Aᵀ.adjugate i j : ℝ)
  have hv (y : Vec d) : eval y v = ((A.updateRow i y).det : ℝ) := by
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp only [eval, v, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  by_contra hn
  have hzero : v = 0 := hS v fun y hy => by
    have he : (A.updateRow i y).det = 0 := by
      by_contra h
      exact hn ⟨y, hy, h⟩
    rw [hv, he, Int.cast_zero]
  have h := hv (A i)
  rw [hzero, Matrix.updateRow_eq_self] at h
  exact ha (by simpa [eval] using h.symm)

private theorem fill_rows (S : Finset (Vec d)) (hS : spans S) (I : Finset (Fin d)) :
    ∃ A : Matrix (Fin d) (Fin d) ℤ, (∀ i ∈ I, A i ∈ S) ∧ A.det ≠ 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨A, hrows, ha⟩ := ih
    obtain ⟨y, hy, hn⟩ := replace_row S hS A ha i
    refine ⟨A.updateRow i y, ?_, hn⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [Matrix.updateRow_self]
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Matrix.updateRow_ne hji]
      exact hrows j hj

private theorem max_stack (S : Finset (Vec d)) (hS : spans S) :
    ∃ H : Matrix (Fin d) (Fin d) ℤ, (∀ i, H i ∈ S) ∧ H.det ≠ 0 ∧
      ∀ y ∈ S, ∀ i, |Hᵀ.cramer y i| ≤ |H.det| := by
  classical
  obtain ⟨A, hrows, ha⟩ := fill_rows S hS univ
  let stack (p : Fin d → ↥S) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i => (p i).val
  let a : Fin d → ↥S := fun i => ⟨A i, hrows i (mem_univ i)⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image univ (fun q => |(stack q).det|)
    ⟨a, mem_univ a⟩
  let H := stack p
  have hm (M : Matrix (Fin d) (Fin d) ℤ) (h : ∀ i, M i ∈ S) : |M.det| ≤ |H.det| :=
    hp (fun i => ⟨M i, h i⟩) (mem_univ _)
  have hH : ∀ i, H i ∈ S := fun i => (p i).property
  refine ⟨H, hH, abs_pos.mp ((abs_pos.mpr ha).trans_le
    (hm A fun i => hrows i (mem_univ i))), ?_⟩
  intro y hy i
  rw [Matrix.cramer_transpose_apply]
  apply hm
  intro j
  by_cases h : j = i
  · subst j
    rwa [Matrix.updateRow_self]
  · rw [Matrix.updateRow_ne h]
    exact hH j

private theorem quotient_card (f : Vec d →ₗ[ℤ] Vec d) (hf : f.det ≠ 0) :
    Nat.card (Vec d ⧸ LinearMap.range f) = f.det.natAbs := by
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    exact hf (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  exact (Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hi)).symm

private theorem triple_sep {a b z D : ℤ} (ha : |a| ≤ |D|) (hb : |b| ≤ |D|)
    (hD : D ≠ 0) (hz : 3 * (D * z) = a - b) : z = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hD
  have hz1 : 1 ≤ |z| := by
    have := abs_pos.mpr hn
    omega
  have hl := le_mul_of_one_le_right (abs_nonneg D) hz1
  have hu : |(3 : ℤ) * (D * z)| ≤ |D| + |D| :=
    hz ▸ (abs_sub a b).trans (add_le_add ha hb)
  rw [abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 3)] at hu
  omega

theorem counting : Counting := by
  intro d S hS
  obtain ⟨H, hH, hd, hm⟩ := max_stack S hS
  let f : Vec d →ₗ[ℤ] Vec d := Matrix.toLin' ((3 : ℤ) • Hᵀ)
  have hdet : f.det = (3 : ℤ)^d * H.det := by
    simp only [f, LinearMap.det_toLin', Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]
  have hfn : f.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hd
  have hcard := quotient_card f hfn
  let Q := Vec d ⧸ LinearMap.range f
  let q : ↥S → Q := fun x => Submodule.Quotient.mk x.val
  have hi : Function.Injective q := by
    intro x y heq
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (LinearMap.range f)).mp heq
    have he (i : Fin d) : 3 * (H.det * z i) = Hᵀ.cramer x.val i - Hᵀ.cramer y.val i := by
      have h := congrFun (congrArg Hᵀ.cramer hz) i
      rw [map_sub, Pi.sub_apply] at h
      refine Eq.trans ?_ h
      change _ = (Hᵀ.cramer (((3 : ℤ) • Hᵀ) *ᵥ z)) i
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.det_transpose]
      rfl
    have hzero : z = 0 := funext fun i =>
      triple_sep (hm x.val x.property i) (hm y.val y.property i) hd (he i)
    rw [hzero, map_zero] at hz
    exact Subtype.ext (sub_eq_zero.mp hz.symm)
  haveI : Finite Q := Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hfn)
  have hle : S.card ≤ f.det.natAbs := by
    rw [← hcard]
    simpa only [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] using
      Nat.card_le_card_of_injective q hi
  refine ⟨H, hH, by simpa [detR] using hd, ?_⟩
  have hreal : (S.card : ℝ) ≤ (f.det.natAbs : ℝ) := by exact_mod_cast hle
  simpa [hdet, Nat.cast_natAbs, abs_mul, abs_pow, detR] using hreal

#print axioms counting

end
end Chow
