import ProductRotate
/-! Product extension of §5. Approximate the input moment on finite-dimensional subspaces. -/
namespace HeatCube.Replicas
open Finset Rotation
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} {n : ℕ} {p a b : ℝ} {L : Law Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : VectorObs Ω n E}

/-- Product extension of §5, (2). A test in the subspace sees the same scalar projection. -/
lemma projected (u : VectorObs Ω n E) (K : Submodule ℝ E) [FiniteDimensional ℝ K] (w : K) :
    scalar w (cut K u) = scalar (w:E) u := by
  funext z x; simp [scalar, cut]

/-- Product extension of §5, (2). Orthogonal projection cannot increase the vector moment. -/
lemma momentCut (hp : 0 < p) (hu : Regular L p u) (K : Submodule ℝ E) [FiniteDimensional ℝ K] :
    vm L p (cut K u) ≤ vm L p u :=
  avMono (hu.finite K) hu.dom (fun z => mean_le_mean (fun x =>
    Real.rpow_le_rpow (norm_nonneg _) (K.norm_orthogonalProjection_apply_le (u z x)) hp.le))

/-- Product extension of §5, (2). A strict violation persists on a finite-dimensional subspace by regularity. -/
lemma compareObs (hp : 0 < p) (ha : 0 < a) (hb : 0 ≤ b)
    (hu : Regular L p u) (hv : Regular L p v)
    (h : ∀ w, a * eMoment L p (scalar w u) ≤ b * eMoment L p (scalar w v)) :
    a * vm L p u ≤ b * vm L p v := by
  by_contra! hcon
  obtain ⟨K,hK,hl⟩ := hu.approx _ ((div_lt_iff₀' ha).mpr hcon)
  have he : a * vm L p (cut K u) ≤ b * vm L p (cut K v) := by
    refine finiteCompare hp ha.le hb (hu.finite K) (hv.finite K) ?_ ?_ ?_
    · intro w; simp_rw [projected]; exact hu.coord _
    · intro w; simp_rw [projected]; exact hv.coord _
    · intro w; rw [projected,projected]; exact h _
  exact (not_lt.mpr (he.trans (mul_le_mul_of_nonneg_left (momentCut hp hv K) hb)))
    ((div_lt_iff₀' ha).mp hl)

/-- Product extension of §5, (2). Transfer the generator and heat estimates from scalar observations. -/
theorem productHilbertBound : ProductHilbertBound := by
  intro Ω E _ _ n m d p t A F G V hd hp ht hF hG hV hf hg hv c
  have hp0 : 0 < p := by linarith
  have hc : 0 < c := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hp' : 0 < p-1 := by linarith
    unfold c eRate; positivity
  have h := fun w => (productBound Ω n m d p t A (scalar w F) hd hp ht (hf w).1 (hf w).2).2.2
  constructor
  · rw [norm_equiv_power hp0 hc.le (vmPos hF.dom) (vmPos hG.dom), ← one_mul (vm A.law p G)]
    refine compareObs hp0 (by positivity) zero_le_one hF hG (fun w => ?_)
    rw [one_mul, hg]
    exact (norm_equiv_power hp0 hc.le (ePos (hf w).1)
      (ePos (A := A) (f := A.gen (scalar w F))
        (A.P.sum_mem fun S _ => A.P.smul_mem _ (A.stableP _ (hf w).1 S)))).mp (h w).1
  · rw [← one_mul (vm A.law p V)]
    refine compareObs hp0 zero_lt_one (Real.exp_pos _).le hV hF (fun w => ?_)
    rw [one_mul, hv]; exact (h w).2
#print axioms productHilbertBound
end
end HeatCube.Replicas
