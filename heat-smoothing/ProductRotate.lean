import ProductFlow
/-! Product analogue of §5, (2). Apply the same sphere argument as on the cube.
Here each finite mixture must also belong to the domain of the expectation. -/
namespace HeatCube.Replicas
open Finset Rotation
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} {n : ℕ} {p a b : ℝ} {L : Law Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : VectorObs Ω n E}

/-- Product extension of §5, (2). Average a rotated test over the selectors at fixed samples. -/
def observe (u : VectorObs Ω n E) (g : E → ℝ) (R : E ≃ₗᵢ[ℝ] E) (z : Ω) :=
  mean (fun x => g (R (u z x)))

/-- Product extension of §5, (2). Exchange the selector average and the finite mixture. -/
lemma observeSum (u : VectorObs Ω n E) (g : E → ℝ) (R : E ≃ₗᵢ[ℝ] E) (t : Finset E)
    (T : E → E ≃ₗᵢ[ℝ] E) :
    observe u (fun x => (∑ i ∈ t, g (T i x)) / t.card) R =
      fun z => (∑ i ∈ t, observe u g (R.trans (T i)) z) * (t.card:ℝ)⁻¹ := by
  funext z; simp only [observe,div_eq_mul_inv,mean_mul_right,mean_sum]; rfl

/-- Product extension of §5, (2). Linear combinations preserve integrability of the rotated tests. -/
lemma mixDom {F g : E → ℝ} (h : Mix F g)
    (hu : ∀ R, observe u F R ∈ L.dom) (R : E ≃ₗᵢ[ℝ] E) : observe u g R ∈ L.dom := by
  induction h generalizing R with
  | base => exact hu R
  | avg hg t ht T ih =>
    rw [observeSum]
    exact dRight _ (dSum _ _ (fun i _ => ih _))

/-- Product extension of §5, (2). Average a comparison over rotations inside the expectation. -/
lemma mixCmp {F g : E → ℝ} (h : Mix F g)
    (hc : ∀ R, a * L.avg (observe u F R) ≤ b * L.avg (observe v F R)) (R : E ≃ₗᵢ[ℝ] E) :
    a * L.avg (observe u g R) ≤ b * L.avg (observe v g R) := by
  induction h generalizing R with
  | base => exact hc R
  | avg hg t ht T ih =>
    simp only [observeSum, avRight, avSum, ← mul_assoc, mul_sum]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => ih _) (by positivity)

omit [InnerProductSpace ℝ E] in
/-- Product extension of §5, (2). The expected vector moment is nonnegative. -/
lemma vmPos (hu : (fun z => mean (fun x => ‖u z x‖ ^ p)) ∈ L.dom) : 0 ≤ vm L p u :=
  L.pos _ hu (fun _ => mean_nonneg (fun _ => by positivity))

/-- Product extension of §5, (2). Compare projected moments and then remove the uniform approximation error. -/
lemma finiteCompare [FiniteDimensional ℝ E] (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (fun z => mean (fun x => ‖u z x‖ ^ p)) ∈ L.dom)
    (hv : (fun z => mean (fun x => ‖v z x‖ ^ p)) ∈ L.dom)
    (hu' : ∀ w, (fun z => moment p (scalar w u z)) ∈ L.dom)
    (hv' : ∀ w, (fun z => moment p (scalar w v z)) ∈ L.dom)
    (h : ∀ w, a * eMoment L p (scalar w u) ≤ b * eMoment L p (scalar w v)) :
    a * vm L p u ≤ b * vm L p v := by
  apply normApproximation (E := E) hp (mul_nonneg hb (vmPos hv))
  intro e g l r hm hs
  let F (z : E) := |⟪e,z⟫| ^ p
  let I := LinearIsometryEquiv.refl ℝ E
  have eq : ∀ (u : VectorObs Ω n E) (R : E ≃ₗᵢ[ℝ] E),
      observe u F R = (fun z => moment p (scalar (R.symm e) u z)) := by
    intros u R; funext; simp [observe, F, moment, scalar, ← R.inner_map_map (R.symm e)]
  have hcomp := mixCmp (L := L) (u := u) (v := v) (a := a) (b := b) hm
    (fun R => by rw [eq,eq]; exact h _) I
  have hL := avMono (dMul l hu)
    (mixDom (u := u) hm (fun R => by rw [eq]; exact hu' _) I) (fun z => by
      rw [← mean_mul_left]
      exact mean_le_mean fun x => (hs (u z x)).1)
  have hR := avMono (mixDom (u := v) hm (fun R => by rw [eq]; exact hv' _) I)
    (dMul r hv) (fun z => by
      rw [← mean_mul_left]
      exact mean_le_mean fun x => (hs (v z x)).2)
  rw [avMul] at hL hR
  have key := (mul_le_mul_of_nonneg_left hL ha).trans
    (hcomp.trans (mul_le_mul_of_nonneg_left hR hb))
  rw [mul_left_comm a, mul_left_comm b] at key
  exact key

end
end HeatCube.Replicas
