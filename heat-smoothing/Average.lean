import Rotation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! §5. Replace the Gaussian projection identity by uniform approximation on the
sphere. The comparison principle is shared by the cube and product proofs. -/

namespace HeatCube.Rotation
open Metric Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : ℝ} {ι : Type*} [Fintype ι]

/-- §5, proof of (2) by finite rotation averages. Optimize the common lower bound. A peak above it would improve it by the net argument. -/
lemma spread [FiniteDimensional ℝ E] {F : E → ℝ} (hf : Continuous F)
    (h0 : ∀ x, ‖x‖ = 1 → 0 ≤ F x) (h1 : ∀ x, ‖x‖ = 1 → F x ≤ 1)
    {e : E} (he : ‖e‖ = 1) (heF : F e = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ g, Mix F g ∧
        ∀ x, ‖x‖ = 1 → C - a ≤ g x ∧ g x ≤ C + 2*a := by
  let L := floors F
  have hn : L.Nonempty := ⟨0, F, Mix.base, h0⟩
  have hb : BddAbove L := by
    refine ⟨1, ?_⟩
    rintro c ⟨g,hg,hc⟩
    exact (hc e he).trans (hg.upper h1 e he)
  have hc : 0 < sSup L := by
    obtain ⟨s,hs,h⟩ := net hf (a := 1/2) (by norm_num) he
    have hh := h Mix.base 0 h0 e he (by rw [heF]; norm_num)
    exact lt_of_lt_of_le (by have := cardpos hs; positivity) (le_csSup hb hh)
  refine ⟨sSup L, hc, ?_⟩
  intro a ha
  obtain ⟨s,hs,h⟩ := net hf ha he
  have hpos := cardpos hs
  obtain ⟨c,hm,hc'⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup L) (lt_min ha (div_pos ha hpos)))
  have hle := le_csSup hb hm
  obtain ⟨g,hg,hg'⟩ := hm
  refine ⟨g,hg,fun x hx => ⟨?_,?_⟩⟩
  · exact le_trans (by linarith [min_le_left a (a / s.card)]) (hg' x hx)
  · by_contra! hbad
    have h' := le_csSup hb (h hg c hg' x hx (by linarith))
    linarith [min_le_right a (a / s.card)]

/-- §5, proof of (2) by finite rotation averages. Extend the approximation on the sphere by p-homogeneity. -/
lemma sandwich {F g : E → ℝ} {a b : ℝ} (hp : 0 < p) (h : Mix F g)
    (hF : ∀ (c : ℝ), 0 ≤ c → ∀ x, F (c • x) = c ^ p * F x)
    (hg : ∀ x, ‖x‖ = 1 → a ≤ g x ∧ g x ≤ b) (x : E) :
    a * ‖x‖ ^ p ≤ g x ∧ g x ≤ b * ‖x‖ ^ p := by
  by_cases hx : x = 0
  · have hh := h.hom hF 0 le_rfl x
    simp [Real.zero_rpow hp.ne'] at hh
    simp [hx, hh, Real.zero_rpow hp.ne']
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : g x = ‖x‖ ^ p * g y := by
    have h' := h.hom hF ‖x‖ (norm_nonneg _) y
    rwa [show ‖x‖ • y = x by simp [y, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]] at h'
  rw [he,mul_comm a,mul_comm b]
  exact ⟨mul_le_mul_of_nonneg_left (hg y hy).1 (by positivity),
    mul_le_mul_of_nonneg_left (hg y hy).2 (by positivity)⟩

/-- §5, proof of (2) by finite rotation averages. An arbitrarily small two-sided error leaves the desired comparison. -/
private lemma removeSlack {X Y C : ℝ} (hy : 0 ≤ Y) (hC : 0 < C)
    (bounds : ∀ a : ℝ, 0 < a → (C-a)*X ≤ (C+2*a)*Y) : X ≤ Y := by
  by_contra! hbad
  -- Spend half the alleged gap on the two approximation errors.
  have ht : 0 < X + 2*Y := by linarith
  let a := C * (X-Y) / (X+2*Y) / 2
  have hpos : 0 < C * (X-Y) := mul_pos hC (by linarith)
  have hsmall : a * (X+2*Y) < C * (X-Y) := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht.ne']
    linarith
  have key := bounds a (by unfold a; positivity)
  linarith

/-- §5, proof of (2) by finite rotation averages. It suffices to compare mixtures between two multiples of the norm power. -/
lemma normApproximation [FiniteDimensional ℝ E] (hp : 0 < p) {X Y : ℝ} (hy : 0 ≤ Y)
    (compare : ∀ (e : E) (g : E → ℝ) (l u : ℝ), Mix (fun z => |⟪e,z⟫| ^ p) g →
      (∀ z, l * ‖z‖ ^ p ≤ g z ∧ g z ≤ u * ‖z‖ ^ p) → l * X ≤ u * Y) : X ≤ Y := by
  by_cases h0 : ∀ x : E, x = 0
  · have key := compare 0 _ 1 1 Mix.base (fun z => by simp [h0, Real.zero_rpow hp.ne'])
    simpa using key
  push Not at h0
  obtain ⟨x,hx⟩ := h0
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let F (z : E) := |⟪e,z⟫| ^ p
  have hc : Continuous F := by
    unfold F
    exact (Real.continuous_rpow_const hp.le).comp
      (show Continuous (fun z : E => |⟪e,z⟫|) from (continuous_const.inner continuous_id).abs)
  have hzero : ∀ z, ‖z‖ = 1 → 0 ≤ F z := fun z _ => by unfold F; positivity
  have hone : ∀ z, ‖z‖ = 1 → F z ≤ 1 := by
    intro z hz
    exact Real.rpow_le_one (abs_nonneg _) ((abs_real_inner_le_norm e z).trans (by simp [hz,he])) hp.le
  obtain ⟨C,hC,hg⟩ := spread hc hzero hone he (by simp [F,he])
  have hom : ∀ c : ℝ, 0 ≤ c → ∀ z, F (c • z) = c ^ p * F z := by
    intro c hc' z
    unfold F
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg hc', Real.mul_rpow hc' (abs_nonneg _)]
  apply removeSlack hy hC
  intro a ha
  obtain ⟨g,hm,hl⟩ := hg a ha
  exact compare e g _ _ hm (sandwich hp hm hom hl)

/-- §5, proof of (2) by finite rotation averages. Sum the two pointwise bounds and use the scalar comparison on each rotation. -/
lemma compareFinite [FiniteDimensional ℝ E] (hp : 0 < p)
    (u v : ι → E) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ w : E, A * (∑ i, |⟪w,u i⟫| ^ p) ≤ B * (∑ i, |⟪w,v i⟫| ^ p)) :
    A * (∑ i, ‖u i‖ ^ p) ≤ B * (∑ i, ‖v i‖ ^ p) := by
  apply normApproximation (E := E) hp (by positivity)
  intro e g l r hm hs
  have hcomp := hm.compare (u := u) (v := v) (A := A) (B := B) (by
    intro R
    simpa [← R.inner_map_map (R.symm e)] using h (R.symm e)) (LinearIsometryEquiv.refl ℝ E)
  change A * (∑ i, g (u i)) ≤ B * (∑ i, g (v i)) at hcomp
  have lb := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => (hs (u i)).1)) ha
  have ub := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => (hs (v i)).2)) hb
  have key := lb.trans (hcomp.trans ub)
  rw [← mul_sum, ← mul_sum, mul_left_comm A, mul_left_comm B] at key
  exact key

/-- §5, proof of (2) by finite rotation averages. Restrict to the finite-dimensional span of both lists of values. -/
theorem compareNorms (hp : 0 < p) (u v : ι → E) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ w : E, A * (∑ i, |⟪w,u i⟫| ^ p) ≤ B * (∑ i, |⟪w,v i⟫| ^ p)) :
    A * (∑ i, ‖u i‖ ^ p) ≤ B * (∑ i, ‖v i‖ ^ p) := by
  let K := Submodule.span ℝ (Set.range u ∪ Set.range v)
  haveI : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range v))
  let a : ι → K := fun i => ⟨u i, Submodule.subset_span (Or.inl ⟨i,rfl⟩)⟩
  let b : ι → K := fun i => ⟨v i, Submodule.subset_span (Or.inr ⟨i,rfl⟩)⟩
  exact compareFinite hp a b ha hb (fun w => h w.val)

end
end HeatCube.Rotation
