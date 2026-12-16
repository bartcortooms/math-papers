import ReplicaMean

/-!
# Erasure averaged over sample arrays

This is the averaging step of `products.md` §1, equation (1), extending
§2, Lemma 2 (`erasure`) of `heat.tex`. Here `δ` is the marking probability
for selectors, called `α` in the note. The original resampling probability
at `w = 0` in that equation is `3δ/4`.

The model gives a linear expectation whose positivity is guaranteed on
`law.dom`. We check membership there before averaging the pointwise
bound of `blockErase`. Only the averaged moments need to be compared.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Auxiliary to §2, Lemma 2 (`erasure`). Choose signs after taking expectations
to bound the sum of their absolute values by the expected pointwise bound.
Only the summands and the bound need to lie in the domain of positivity. -/
lemma avAbs {L : Law Ω} {t : Finset ι} {F : ι → Ω → ℝ} {u : Ω → ℝ}
    (hF : ∀ i ∈ t, F i ∈ L.dom) (hu : u ∈ L.dom)
    (h : ∀ a, ∑ i ∈ t, |F i a| ≤ u a) :
    ∑ i ∈ t, |L.avg (F i)| ≤ L.avg u := by
  let c (i : ι) : ℝ := if L.avg (F i) < 0 then -1 else 1
  have absAsSigned : ∀ i, |L.avg (F i)| = c i * L.avg (F i) := by
    intro i; unfold c; split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (not_lt.mp h)]
  simp_rw [absAsSigned, ← avMul, ← avSum]
  refine avMono (dSum _ _ fun i hi => dMul (c i) (hF i hi)) hu (fun a => ?_)
  refine (sum_le_sum (fun i _ => ?_)).trans (h a)
  unfold c; split_ifs <;> simp only [one_mul, neg_mul] <;> first | exact le_abs_self _ | exact neg_le_abs _

/-- Block version of the level masses in §2, Lemma 2 (`erasure`).
Writing each level as a linear combination of individual Walsh masses
allows its formation to commute with the sample average. -/
lemma nuLin (B : Fin n → Fin m) (μ : Finset (Fin n) → ℝ) (δ : ℝ) (l : ℕ) :
    nuδ (pushMass B μ) δ l =
      ∑ T, wδ δ T * ∑ S, μ S * (if ((S.image B) ∩ T).card = l then 1 else 0) := by
  simp only [nuδ, markLevels, mark_image, mul_ite, mul_one, mul_zero]

/-- The signed measure of §2, Lemma 2 (`erasure`), averaged over sample
arrays and grouped by the sets of blocks touched by Walsh supports. -/
def masses (L : Law Ω) (B : Fin n → Fin m) (f h : ArrayFn Ω n) :=
  pushMass B (fun S => L.avg (fun a => coeff (f a) S * coeff (h a) S))

/-- Block counterpart of §2, equation (5) (`gen`) before thinning.
The generating polynomial of averaged masses is the pairing for selector noise. -/
lemma genMass (L : Law Ω) (B : Fin n → Fin m) (f h : ArrayFn Ω n) (z : ℝ) :
    (∑ U, masses L B f h U * z ^ U.card) = levelPair L B f h z := by
  unfold masses levelPair
  rw [markSum B _ (fun U => z ^ U.card)]
  simp only [avSum, avRight]

/-- Averaged version of §2, Lemma 2 (`erasure`) for `products.md` §1, equation (1).
If the test has block degree at most `k` and its second moment is at most the
input's p-th moment, the variation costs at most `(1+8*δ)^k` times that moment. -/
lemma meanErase {δ q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    (hsq : (2-2/p)*q=2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {f g : ArrayFn Ω n}
    (hf : f ∈ M.P) (hg : g ∈ M.H) {k : ℕ}
    (hk : ∀ a S, k < (S.image M.block).card → coeff (g a) S = 0)
    (hg2 : dot M.law g g ≤ M.law.avg (fun a => moment p (f a))) :
    ∑ l ∈ range (m+1),
      |nuδ (masses M.law M.block f (fun a x => signedPower (2-2/p) (g a x))) δ l| ≤
      (1+8*δ)^k * M.law.avg (fun a => moment p (f a)) := by
  let h := fun a x => signedPower (2-2/p) (g a x)
  let F := fun l a => nuδ (pushMass M.block
    (fun S => coeff (f a) S * coeff (h a) S)) δ l
  have dualMem : h ∈ M.Q := M.dual g hg
  have averageLevel : ∀ l, nuδ (masses M.law M.block f h) δ l = M.law.avg (F l) := by
    intro l; simp only [F, masses, nuLin, avSum, avMul M.law (wδ δ _), avRight]
  -- Positivity of the law is available only on its specified domain.
  have levelMem : ∀ l, F l ∈ M.law.dom := by
    intro l; unfold F; simp only [nuLin]
    exact dSum _ _ (fun T _ => dMul _ (dSum _ _ (fun S _ =>
      dRight _ (dCoeff (M.pq f hf h dualMem) S))))
  let u := fun a => p⁻¹ * moment p (f a) + q⁻¹ * ((1+8*δ)^k * mean (fun x => g a x ^ 2))
  have boundMem : u ∈ M.law.dom := dAdd (dMul _ (dMom hf)) (dMul _ (dMul _ (dSq hg)))
  -- For each array, use the degree cutoff before averaging the two Young terms.
  have arrayBound : ∀ a, ∑ l ∈ range (m+1), |F l a| ≤ u a := by
    intro a
    refine (blockErase hp hpq hsq h0 h1 (f a) (g a) M.block M.size).trans ?_
    unfold u
    rw [div_eq_inv_mul, div_eq_inv_mul]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hpq.symm.pos).le
    simp only [sq, parseval, mul_sum]
    apply sum_le_sum
    intro S _
    rcases le_or_gt (S.image M.block).card k with hS | hS
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hS) (mul_self_nonneg _)
    · simp [hk a S hS]
  change ∑ l ∈ range (m+1), |nuδ (masses M.law M.block f h) δ l| ≤ _
  simp_rw [averageLevel]
  refine (avAbs (fun i _ => levelMem i) boundMem arrayBound).trans ?_
  -- Absorb both terms into a common multiple of the averaged input moment.
  have momentNonneg := M.law.pos _ (dMom hf) (fun _ => mean_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
  have weightGeOne : (1:ℝ) ≤ (1+8*δ)^k := one_le_pow₀ (by linarith)
  simp only [u, avAdd, avMul, sq]
  unfold dot at hg2
  have weightedTest := mul_le_mul_of_nonneg_left hg2 (by linarith : 0 ≤ (1+8*δ)^k)
  have weightedInput := mul_le_mul_of_nonneg_right weightGeOne momentNonneg
  have youngWeights := congrArg (fun z => z * ((1+8*δ)^k * M.law.avg (fun a => moment p (f a))))
    hpq.inv_add_inv_eq_one
  dsimp only at youngWeights
  linarith only [youngWeights, mul_le_mul_of_nonneg_left weightedTest (inv_pos.mpr hpq.symm.pos).le,
    mul_le_mul_of_nonneg_left weightedInput (inv_pos.mpr hpq.pos).le]

end
end HeatCube.Replicas
