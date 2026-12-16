import TimePeak

/-!
# Time-dependent heat decay on the cube

This proves the real scalar cube case of `time.md`, (1), which refines
`heat.tex`, §1, Theorem 1, (2) (`heat`), at times with `W(t) ≪ L(d)`. Where
the paper gives sufficient decay we use it directly. Otherwise choose a
dyadic step from `t` and maximize the exponentially weighted moment on
`[0,t]`. The two bounds of `TimePeak` force a positive maximum to occur in
the first half, leaving at least half the interval for exponential decay.
-/

namespace HeatCube
noncomputable section
variable {n : ℕ}

/-- Auxiliary for `time.md`, §2, (1). At a late maximum the lower bound from
the test of `heat.tex`, §3, (6) (`decay`), would contradict the upper bound
from §5, proof of (2) (`heat`), since the chosen exponent is strictly smaller
than the derivative bound on the moment. -/
private lemma peak_before_midpoint {d J : ℕ} {s t τ α p : ℝ} (f : Point n → ℝ) (hf : tail d f)
    (hp : 2 ≤ p) (ht : 0 < t) (hα0 : 0 ≤ α) (hα : α ≤ localEnergy d J)
    (hstrict : α < p * (4*(p-1)/p^2) * localEnergy d J)
    (hd : 4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t/2) (hτ : τ ≤ 2/(2:ℝ)^J)
    (he : Real.exp (-τ) = 1 - (1/2:ℝ)^J)
    (hst : s ≤ t) (hm : 0 < moment p (heat s f))
    (hmax : IsMaxOn (fun z => Real.exp (z*α) * moment p (heat z f)) (Set.Icc 0 t) s) :
    s ≤ t/2 := by
  by_contra! hlate
  have lowerEnergy := peakEnergy hp f hf hα0 hα hd hτ0 hτ he hm
    (hmax (show s-τ ∈ Set.Icc 0 t from ⟨by linarith, by linarith [hst]⟩))
  have upperEnergy := timePeak hp ht f hlate hst hmax
  have hpos : 0 ≤ p * (4*(p-1)/p^2) := by
    have h1 : 0 < p-1 := by linarith
    have h2 : 0 < p := by linarith
    positivity
  have a := (mul_le_mul_of_nonneg_left lowerEnergy hpos).trans upperEnergy
  rw [← mul_assoc] at a
  exact (not_lt.mpr a) (mul_lt_mul_of_pos_right hstrict hm)

/-- Finite maximum argument for `time.md`, §2, (1). The bound on the moment
at the maximizing time uses contractivity as in `heat.tex`, §4, proof of
(3) (`energy`). The exponential weight then gives a factor `exp(-αt/2)`. -/
lemma peakBound {d J : ℕ} {t τ α p : ℝ} (f : Point n → ℝ) (hf : tail d f)
    (hp : 2 ≤ p) (ht : 0 < t) (hα0 : 0 ≤ α) (hα : α ≤ localEnergy d J)
    (hstrict : α < p * (4*(p-1)/p^2) * localEnergy d J)
    (hd : 4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t/2) (hτ : τ ≤ 2/(2:ℝ)^J)
    (he : Real.exp (-τ) = 1 - (1/2:ℝ)^J) :
    moment p (heat t f) ≤ Real.exp (-(α*t/2)) * moment p f := by
  let G (z : ℝ) := Real.exp (z*α) * moment p (heat z f)
  have hc : Continuous G := by
    exact continuous_iff_continuousAt.mpr fun z =>
      (((hasDerivAt_mul_const α).exp).fun_mul (hasDeriv_moment hp f z)).continuousAt
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le) hc.continuousOn
  have hh : Real.exp (t*α) * moment p (heat t f) ≤
      Real.exp (s*α) * moment p (heat s f) := hmax (Set.right_mem_Icc.mpr ht.le)
  by_cases hm : 0 < moment p (heat s f)
  · have early := peak_before_midpoint f hf hp ht hα0 hα hstrict hd hτ0 hτt hτ he hs.2 hm hmax
    apply le_of_mul_le_mul_left _ (Real.exp_pos (t*α))
    rw [← mul_assoc, ← Real.exp_add]
    refine hh.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) (heatContract hs.1 hp f)
      (moment_nonneg _ _) (Real.exp_pos _).le)
    nlinarith
  · have hz := hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp hm))
    exact (nonpos_of_mul_nonpos_right hz (Real.exp_pos _)).trans
      (mul_nonneg (Real.exp_pos _).le (moment_nonneg _ _))

/-- Auxiliary to `time.md`, §2, (1). When the loss in `heat.tex`, §1, (2)
(`heat`), is too large, the smaller logarithm is `W(t)`. The dyadic step
chosen from it then meets the degree requirement of `timeCut`. -/
private lemma large_degree_step {d : ℕ} {t : ℝ} (hd : 1 ≤ d) (ht : 0 < t)
    (h : ¬ (Nat.log 2 d : ℝ) + 1 ≤ 16 * min ((Nat.log 2 d : ℝ) + 1) (clockLog t)) :
    ∃ (J : ℕ) (τ : ℝ), (J:ℝ)+1 ≤ 4 * min ((Nat.log 2 d : ℝ) + 1) (clockLog t) ∧
      4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d ∧ 0 ≤ τ ∧ τ ≤ t/2 ∧ τ ≤ 2/(2:ℝ)^J ∧
      Real.exp (-τ) = 1 - (1/2:ℝ)^J := by
  let L := (Nat.log 2 d : ℝ) + 1
  let m := min L (clockLog t)
  have hL : 0 < L := by unfold L; positivity
  change ¬ L ≤ 16*m at h
  have heq : m = clockLog t := min_eq_right (by
    by_contra! hx
    have he : m = L := min_eq_left hx.le
    linarith)
  obtain ⟨J,τ,hJ,hτ0,hτt,hτ,he⟩ := dyadicTime ht
  rw [← heq] at hJ
  have hbig : 4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d := by
    by_contra! hbad
    have := smallDegree hd hbad
    change L ≤ _ at this
    linarith
  exact ⟨J, τ, hJ, hbig, hτ0, hτt, hτ, he⟩

/-- Scalar cube case of `time.md`, (1), after raising to the power `p`.
If `L(d) ≤ 16m`, use Theorem 1 of `heat.tex`, §1, (2) (`heat`). Otherwise
`m = W(t)`, and the peak estimate applies with the dyadic step from `t`. -/
theorem smallTimeBound : SmallTimeBound := by
  intro n d p t f hd hp ht hf
  let L := (Nat.log 2 d : ℝ) + 1
  let m := min L (clockLog t)
  have hL : 0 < L := by unfold L; positivity
  have hm : 0 < m := lt_min hL (by linarith [clockLog_one t])
  have hp0 : 0 < p := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpp : 0 < p-1 := by linarith
  let b := (p-1)/p
  have hb : 0 < b := div_pos hpp hp0
  let α := b * (d / (32768*m^2))
  have hα : 0 < α := by unfold α; positivity
  change moment p (heat t f) ≤ Real.exp (-((p-1)*d*t/(65536*p*m^2))) * moment p f
  rw [show (p-1)*d*t/(65536*p*m^2) = α*t/2 by unfold α b; field_simp; ring]
  by_cases h : L ≤ 16*m
  · refine (heatBound n d p t f hd hp ht.le hf).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (moment_nonneg _ _))
    have hden : 1024*L^2 ≤ 8*(32768*m^2) := by
      have h2 := pow_le_pow_left₀ hL.le h 2
      linarith
    have hr : d/(8*(32768*m^2)) ≤ rate d :=
      div_le_div_of_nonneg_left hd0.le (by positivity) hden
    have rateComparison := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hb.le) ht.le
    rw [show 4*(p-1)/p = 4*b by unfold b; ring]
    have hid : b * (d / (8 * (32768*m^2))) * t = α*t/8 := by
      unfold α
      field_simp
    rw [hid] at rateComparison
    linarith
  · obtain ⟨J,τ,hJ,hbig,hτ0,hτt,hτ,he⟩ := large_degree_step hd ht h
    change (J:ℝ) + 1 ≤ 4 * m at hJ
    -- J + 1 ≤ 4m makes the prescribed rate smaller than the energy threshold.
    have hle : d / (32768*m^2) ≤ localEnergy d J := by
      unfold localEnergy
      refine div_le_div_of_nonneg_left hd0.le (by positivity) ?_
      have h2 := pow_le_pow_left₀ (by positivity) hJ 2
      linarith [sq_nonneg m]
    have hratio : α ≤ b * localEnergy d J := mul_le_mul_of_nonneg_left hle hb.le
    have hα' : α ≤ localEnergy d J := hratio.trans
      (mul_le_of_le_one_left (by unfold localEnergy; positivity)
        ((div_le_one hp0).mpr (by linarith)))
    have he' : p * (4*(p-1)/p^2) = 4*b := by unfold b; field_simp
    have hs : α < p * (4*(p-1)/p^2) * localEnergy d J := by
      rw [he']; linarith
    exact peakBound f hf hp ht hα.le hα' hs hbig hτ0 hτt hτ he

#print axioms smallTimeBound
end
end HeatCube
