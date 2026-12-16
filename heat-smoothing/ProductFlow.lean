import ProductCurve

/-!
# Exponential decay of the product heat flow

This is the product counterpart of §5 of `heat.tex`, Theorem 1, (1)–(2). The
rate uses the product energy estimate of `products.md`, §3. A maximum argument
replaces differentiation of the expected pth moment. At a positive maximum
of the penalized weighted moment, a differentiable lower bound touches it
and must have nonnegative left derivative. The pairing bound forces that
derivative to be strictly negative.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- Initial condition for the product version of §5, (2). At time zero all
spectral multipliers equal one, so summing the projections recovers the observation. -/
lemma flowInitial (hf : f ∈ A.P) : A.flow 0 f = f := by
  simpa [Independent.flow] using A.decompose f (A.incl hf)

/-- Tail invariance in the proof of §5, (2) on products. The scalar multiplier
at each level preserves the vanishing of every component of size below d. -/
lemma flowTail {d : ℕ} (hf : f ∈ A.P) (ht : A.tail d f) (s : ℝ) : A.tail d (A.flow s f) := by
  intro S hs; rw [flowProj hf, ht S hs, smul_zero]

/-- Product analogue of the heat estimate in Theorem 1, (2), raised to the pth
power. Use the pairing bound corresponding to (1) at a maximum of a weighted moment.
The fixed norming test there avoids interchanging a derivative and expectation in §5. -/
lemma independentHeat {d : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (hf : f ∈ A.P) (hft : A.tail d f) :
    let c := 4*(p-1)/p^2 * eRate d
    eMoment A.law p (A.flow t f) ≤ Real.exp (-(p*c)*t) * eMoment A.law p f := by
  intro c
  -- The desired decay is equivalent to W t ≤ W 0 for the exponentially weighted moment.
  let R (s : ℝ) := eMoment A.law p (A.flow s f)
  let W (s : ℝ) := Real.exp (s*(p*c)) * R s
  have hInitial : W 0 = eMoment A.law p f := by simp [W,R,flowInitial hf]
  have hContinuous : Continuous W := (by fun_prop : Continuous (fun s : ℝ => Real.exp (s*(p*c)))).mul
    (flowCont hp hf)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t*(p*c)))
  rw [← mul_assoc (Real.exp _), ← Real.exp_add, show t*(p*c) + -(p*c)*t = 0 by ring,
    Real.exp_zero, one_mul, ← hInitial]
  change W t ≤ W 0
  by_contra! hcon
  have ht0 : 0 < t := ht.lt_of_ne (by rintro rfl; exact lt_irrefl _ hcon)
  -- Subtract a linear penalty equal at t to half the alleged gain. The maximum stays away from 0.
  let ε := (W t - W 0)/(2*t)
  have hPenalty : 0 < ε := div_pos (by linarith) (by positivity)
  have hGain : W 0 < W t - ε*t := by
    have hHalfGain : ε*t = (W t-W 0)/2 := by unfold ε; field_simp
    linarith
  let V (s : ℝ) := W s - s * ε
  have hPenalized : Continuous V := hContinuous.sub (continuous_id.mul continuous_const)
  obtain ⟨s,hs,hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hPenalized.continuousOn
  have hs0 : 0 < s := hs.1.lt_of_ne (by
    rintro rfl
    have h := hmax (Set.right_mem_Icc.mpr ht)
    change W t - t * ε ≤ W 0 - 0 * ε at h
    linarith)
  -- At the maximum s, freeze the norming test G. Young's inequality gives U ≤ R with equality at s.
  let G := norming p (A.flow s f)
  let U (u : ℝ) := p * dot A.law (A.flow u f) G - (p-1)*R s
  have hTouch : U s = R s := by unfold U G R; rw [normingEq _ hp]; ring
  have hDerivU : HasDerivAt U (p * -dot A.law (A.gen (A.flow s f)) G) s :=
    ((derivTest hf G s).const_mul p).sub_const _
  have hDerivTest :=
    ((((hasDerivAt_mul_const (p*c)).exp).fun_mul hDerivU).sub (hasDerivAt_mul_const ε))
  -- The differentiable lower bound therefore has a maximum at the very same s.
  have hTestMax : IsMaxOn (fun u => Real.exp (u*(p*c)) * U u - u * ε) (Set.Icc 0 t) s := by
    intro u h
    change Real.exp (u*(p*c)) * U u - u * ε ≤ Real.exp (s*(p*c)) * U s - s * ε
    rw [hTouch]
    refine le_trans ?_ (hmax h)
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (youngPair hp (flowMem hf u) (flowMem hf s))) (Real.exp_pos _).le) le_rfl
  -- The left derivative is nonnegative even if s = t. The pairing bound makes it at most −ε.
  have hLeft := leftPeak hs0 hs.2 hDerivTest hTestMax
  rw [hTouch] at hLeft
  have hPair : c * R s ≤ dot A.law (A.gen (A.flow s f)) G :=
    independentPair hd hp (flowMem hf s) (flowTail hf hft s)
  linarith only [hLeft, hPenalty, mul_le_mul_of_nonneg_left hPair
    (show 0 ≤ Real.exp (s*(p*c)) * p from mul_nonneg (Real.exp_pos _).le (by linarith))]

/-- Scalar estimates for independent copies in `products.md`, §3. These extend
§1, (3) and Theorem 1, (1)–(2) of `heat.tex` with energy rate `eRate d`. The four
conclusions are energy, pairing, generator norm and heat decay of the pth moment. -/
theorem productBound : ProductBound := by
  intro Ω n m d p t A f hd hp ht hf hft F c
  have hc : 0 < c := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hp' : 0 < p-1 := by linarith
    have hp0 : 0 < p := by linarith
    unfold c eRate; positivity
  -- Use the pairing twice, directly and through the scaled Young bound for the generator norm.
  have hGen : A.gen f ∈ A.P := A.P.sum_mem fun S _ => A.P.smul_mem _ (A.stableP _ hf S)
  have hPair := independentPair hd hp hf hft
  exact ⟨independentEnergy hd hp hf hft, hPair, independentNorm hp hf hGen hc hPair,
    independentHeat hd hp ht hf hft⟩

#print axioms productBound
end
end HeatCube.Replicas
