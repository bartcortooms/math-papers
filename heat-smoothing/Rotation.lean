import ExpectedHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! §5, (2). Finite rotation averaging in place of Gaussian projection. The positive span of the functions
x ↦ |⟪e,x⟫|^p contains arbitrarily good uniform approximations to a
positive constant on a finite-dimensional sphere. No measure theory. -/
namespace HeatCube.Rotation
open Metric Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- §5, proof of (2) by finite rotation averages. Start with one test and repeatedly take uniform averages of its rotations. -/
inductive Mix (F : E → ℝ) : (E → ℝ) → Prop
  | base : Mix F F
  | avg {g : E → ℝ} (hg : Mix F g) (s : Finset E) (hs : s.Nonempty)
      (T : E → E ≃ₗᵢ[ℝ] E) : Mix F (fun x => (∑ i ∈ s, g (T i x)) / s.card)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- §5, proof of (2) by finite rotation averages. Every mixture has a positive averaging denominator. -/
lemma cardpos {s : Finset E} (hs : s.Nonempty) : (0 : ℝ) < s.card := by
  exact_mod_cast card_pos.mpr hs

variable {F g : E → ℝ}

/-- §5, proof of (2) by finite rotation averages. A common upper bound on the unit sphere survives averaging. -/
lemma Mix.upper (h : Mix F g) (hF : ∀ x, ‖x‖ = 1 → F x ≤ 1) :
    ∀ x, ‖x‖ = 1 → g x ≤ 1 := by
  induction h with
  | base => exact hF
  | avg hg s hs T ih =>
    intro x hx
    apply (div_le_iff₀ (cardpos hs)).mpr
    simpa using sum_le_sum (s := s) (fun i _ => ih (T i x) (by simp [hx]))

/-- §5, proof of (2) by finite rotation averages. All mixtures inherit one modulus of continuity on the sphere. -/
lemma Mix.modulus {r a : ℝ} (h : Mix F g)
    (hF : ∀ x, ‖x‖ = 1 → ∀ y, ‖y‖ = 1 → dist x y < r → F x - F y ≤ a) :
    ∀ x, ‖x‖ = 1 → ∀ y, ‖y‖ = 1 → dist x y < r → g x - g y ≤ a := by
  induction h with
  | base => exact hF
  | avg hg s hs T ih =>
    intro x hx y hy hxy
    rw [← sub_div, ← sum_sub_distrib, div_le_iff₀ (cardpos hs)]
    have H := sum_le_sum (s := s) fun i _ =>
      ih (T i x) (by simp [hx]) (T i y) (by simp [hy]) (by simpa using hxy)
    simpa only [sum_const, nsmul_eq_mul, mul_comm a] using H

/-- §5, proof of (2) by finite rotation averages. Every mixture keeps the homogeneity of the original test. -/
lemma Mix.hom {p : ℝ} (h : Mix F g)
    (hF : ∀ (c : ℝ), 0 ≤ c → ∀ x, F (c • x) = c ^ p * F x) :
    ∀ (c : ℝ), 0 ≤ c → ∀ x, g (c • x) = c ^ p * g x := by
  induction h with
  | base => exact hF
  | avg hg s hs T ih =>
    intro c hc x
    simp_rw [map_smul, ih c hc, ← mul_sum, mul_div_assoc]

/-- §5, proof of (2) by finite rotation averages. Scalar inequalities valid for every rotation survive a finite mixture. -/
lemma Mix.compare {ι : Type*} [Fintype ι] {u v : ι → E} {A B : ℝ} (h : Mix F g)
    (hF : ∀ R : E ≃ₗᵢ[ℝ] E, A * (∑ i, F (R (u i))) ≤ B * (∑ i, F (R (v i)))) :
    ∀ R : E ≃ₗᵢ[ℝ] E, A * (∑ i, g (R (u i))) ≤ B * (∑ i, g (R (v i))) := by
  induction h with
  | base => exact hF
  | avg hg s hs T ih =>
    intro R
    simp only [← sum_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (cardpos hs).le
    rw [sum_comm, sum_comm (s := univ) (t := s), mul_sum, mul_sum]
    exact sum_le_sum fun i _ => ih (R.trans (T i))

variable [FiniteDimensional ℝ E]

/-- §5, proof of (2) by finite rotation averages. All attainable lower bounds on the sphere. -/
def floors (F : E → ℝ) : Set ℝ :=
  {c | ∃ g, Mix F g ∧ ∀ x, ‖x‖ = 1 → c ≤ g x}

omit [FiniteDimensional ℝ E] in
/-- §5, proof of (2) by finite rotation averages. Reflect each net point to a peak. At every input, at least one summand improves the lower bound. -/
lemma raiseFloor {a r c : ℝ} {z : E} (hz : ‖z‖ = 1) (hg : Mix F g)
    (hc : ∀ x, ‖x‖ = 1 → c ≤ g x) (high : c + 2*a ≤ g z)
    (hF : ∀ x, ‖x‖ = 1 → ∀ y, ‖y‖ = 1 → dist x y < r → F x - F y ≤ a)
    (s : Finset E) (hs : s.Nonempty) (hs1 : ∀ i ∈ s, ‖i‖ = 1)
    (cov : ∀ x, ‖x‖ = 1 → ∃ i ∈ s, dist x i < r) :
    c + a / s.card ∈ floors F := by
  let T (i : E) := (Submodule.span ℝ ({i - z} : Set E))ᗮ.reflection
  refine ⟨_, Mix.avg hg s hs T, ?_⟩
  intro x hx
  obtain ⟨i,hi,hr⟩ := cov x hx
  have he : T i i = z := Submodule.reflection_sub ((hs1 i hi).trans hz.symm)
  have hdist : dist z (T i x) < r := by
    rw [← he, (T i).isometry.dist_eq, dist_comm]
    exact hr
  have h := hg.modulus hF z hz (T i x) (by simp [hx]) hdist
  have h1 : g (T i x) - c ≤ ∑ j ∈ s, (g (T j x) - c) :=
    single_le_sum (f := fun j => g (T j x) - c)
      (fun j _ => sub_nonneg.mpr (hc _ (by simp [hx]))) hi
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  rw [le_div_iff₀ (cardpos hs), add_mul, div_mul_cancel₀ _ (cardpos hs).ne']
  linarith

/-- §5, proof of (2) by finite rotation averages. Compactness gives one finite net for every mixture at this accuracy. -/
lemma net (hF : Continuous F) {a : ℝ} (ha : 0 < a) {z : E} (hz : ‖z‖ = 1) :
    ∃ (s : Finset E), s.Nonempty ∧ ∀ {g}, Mix F g → ∀ c, (∀ x, ‖x‖ = 1 → c ≤ g x) →
      ∀ w, ‖w‖ = 1 → c + 2*a ≤ g w → c + a / s.card ∈ floors F := by
  classical
  have H := isCompact_sphere (0 : E) 1
  obtain ⟨r, hr, hm⟩ := Metric.uniformContinuousOn_iff.mp
    (H.uniformContinuousOn_of_continuous hF.continuousOn) a ha
  obtain ⟨t, hts, ht, hcov⟩ := H.finite_cover_balls hr
  have h1 : ∀ i ∈ ht.toFinset, ‖i‖ = 1 := fun i hi =>
    mem_sphere_zero_iff_norm.mp (hts (ht.mem_toFinset.mp hi))
  have cov : ∀ x, ‖x‖ = 1 → ∃ i ∈ ht.toFinset, dist x i < r := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (mem_sphere_zero_iff_norm.mpr hx))
    obtain ⟨hit,hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, ht.mem_toFinset.mpr hit, hxi⟩
  obtain ⟨i,hi,_⟩ := cov z hz
  have hs : ht.toFinset.Nonempty := ⟨i,hi⟩
  refine ⟨_, hs, fun hg c hc w hw h => raiseFloor hw hg hc h ?_ _ hs h1 cov⟩
  intro x hx y hy hxy
  have hd := hm x (mem_sphere_zero_iff_norm.mpr hx) y (mem_sphere_zero_iff_norm.mpr hy) hxy
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans hd.le
end
end HeatCube.Rotation
