import ReplicaErase

/-!
# Decay of the product test

This is the analogue of §3, equation (6) (`decay`) of `heat.tex` for the
four-sample construction of `products.md` §§1–3. Thinning acts on sets of blocks.
The generating polynomial agrees with the original pairing at
`1/4 + 3z/4`, so the tail assumption applies before the change of variable.

The selector mass bound gives `B = 8k` and the initial affine estimate
gives `D = d/9`. The paper's cube estimate instead uses `2k` and `d`.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Auxiliary to §3, equation (6) (`decay`) in the product extension.
Divide the thinned masses by the positive scale `R`, verify the hypotheses
of the shifted Lemma 3 (`thin`), and restore `R` in the constant term bound. -/
lemma applyShift {d k : ℕ} (J : ℕ) {μ : Finset (Fin m) → ℝ} {b : ℕ → ℝ}
    (ht : ∀ i < d, b i = 0)
    (hs : ∀ z, ∑ U, μ U * z ^ U.card = Affine.eval m b (1/4+3/4*z))
    {R : ℝ} (hR : 0 < R)
    (hm : ∀ j : ℕ, ∑ i ∈ range (m+1), |nuδ μ ((1/2)^j) i| ≤ (1+8*((1:ℝ)/2)^j)^k * R) :
    |∑ U, μ U * (1-(1/2)^J)^U.card| ≤
      Real.exp ((8*k*((J:ℝ)+1) - d/9/((J:ℝ)+1))/2^J)*R := by
  let ν := fun j i => nuδ μ ((1/2)^j) i / R
  have thinningData : HeatThinning.Data m 0 J (8*k) ν := by
    refine ⟨?_, ?_, by intros; omega⟩
    -- Passing from j to j+1 halves the marking probability.
    · intro j _ i hi
      have halveRate : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
      unfold ν; rw [halveRate, nu_step _ _ i (Nat.lt_succ_of_le hi), sum_div]
      exact sum_congr rfl fun _ _ => by ring
    -- Bound the variation of the normalized masses by exp (8k / 2^j).
    · intro j _
      simp only [HeatThinning.M, ν, one_pow, mul_one, abs_div, abs_of_pos hR, ← sum_div]
      rw [div_le_iff₀ hR]
      refine (hm j).trans (mul_le_mul_of_nonneg_right ?_ hR.le)
      have h : 1+8*((1:ℝ)/2)^j ≤ Real.exp (8*(1/2)^j) := by
        linarith [Real.add_one_le_exp (8*((1:ℝ)/2)^j)]
      refine (pow_le_pow_left₀ (by positivity) h k).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; rw [one_div, inv_pow]; field_simp
  -- At stage zero every block is marked, so the generating identity is exact.
  have shiftIdentity : ∀ z, Affine.eval m (ν 0) z =
      Affine.eval m (fun i => b i / R) (1/4+3/4*z) := by
    intro z
    simp only [ν, Affine.eval, div_mul_eq_mul_div, ← sum_div, nu_gen, pow_zero,
      sub_self, zero_add, one_mul]
    simpa only [Affine.eval, div_mul_eq_mul_div] using congrArg (· / R) (hs z)
  have constantBound := Affine.shifted thinningData shiftIdentity (d := d)
    (fun i hi => by rw [ht i hi, zero_div])
  unfold ν at constantBound
  rwa [nu_zero, abs_div, abs_of_pos hR, div_le_iff₀ hR] at constantBound

/-- Product analogue of §3, equation (6) (`decay`), used in `products.md` §3.
The replica identity transfers the original tail to the polynomial before
the affine shift. At selector parameter `1 − 2⁻ᴶ` this bounds the pairing
from above by the exponential factor times the input's p-th moment. -/
theorem testUpper {d k : ℕ} (J : ℕ) (hp : 2 ≤ p) {f g : ArrayFn Ω n}
    (hf : f ∈ M.P) (hg : g ∈ M.H) (ht : tailAt M d f)
    (hk : ∀ a S, k < (S.image M.block).card → coeff (g a) S = 0)
    (hg2 : dot M.law g g ≤ M.law.avg (fun a => moment p (f a)))
    (hR : 0 < M.law.avg (fun a => moment p (f a))) :
    levelPair M.law M.block f (fun a x => signedPower (2-2/p) (g a x)) (1-(1/2)^J) ≤
      Real.exp ((8*k*((J:ℝ)+1) - d/9/((J:ℝ)+1))/2^J)*M.law.avg (fun a => moment p (f a)) := by
  let h := fun a x => signedPower (2-2/p) (g a x)
  let μ := masses M.law M.block f h
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr rfl
  have hsq : (2 - 2 / p) * (p / (p - 1)) = 2 := by field_simp
  -- Keep the original levels separate from the selector levels.
  have replicaIdentity : ∀ z, ∑ U, μ U * z ^ U.card =
      Affine.eval m (fun i => dot M.law (M.part i f) h) (1/4+3/4*z) :=
    fun z => (genMass _ _ _ _ z).trans (M.replica f h (.inl ⟨hf, M.dual g hg⟩) z)
  have tailCoefficients : ∀ i < d, dot M.law (M.part i f) h = 0 := by
    intro i hi; rw [ht i hi]; simp [dot, mean_const]; exact map_zero M.law.avg
  refine (le_abs_self _).trans ?_
  rw [← genMass]
  exact applyShift (k := k) J tailCoefficients replicaIdentity hR (fun j =>
    meanErase hp hpq hsq (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hf hg hk hg2)

end
end HeatCube.Replicas
