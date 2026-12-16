import Erasure
import Thin

/-!
# Applying thinning to the Fourier pairing

Section 3, equation (6) (`decay`) of the heat-smoothing paper. With `s` denoting
the paper's `b = 2/q`, form the signed Fourier measure of `f` and `M_s(g)`.
At retention probabilities `2^(-j)`, Section 2 supplies the variation estimate.
Lemma 3 bounds the mass at zero, which (5) (`gen`) identifies with the pairing.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 3, equation (6) (`decay`), in Walsh coefficients. The bound
uses `B = 2k` in Lemma 3. As explained in Section 8, the formal version of
Lemma 2 gives `(1+2δ)^k`, which suffices for the same exponential bound. -/
theorem thin_apply {p q s : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hsq : s * q = 2)
    (d k J : ℕ) (f g : Point n → ℝ) (hf : moment p f ≤ 1) (hg : mean (fun x => g x ^ 2) ≤ 1)
    (hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0) (ht : tail d f) :
    |∑ S : Finset (Fin n), coeff f S * coeff (fun z => signedPower s (g z)) S *
        (1 - (1 / 2 : ℝ) ^ J) ^ S.card|
      ≤ Real.exp ((2 * (k : ℝ) * ((J : ℝ) + 1) - d / ((J : ℝ) + 1)) / 2 ^ J) := by
  have hdata : HeatThinning.Data n d J (2 * (k : ℝ))
      (fun j l => nuδ (fun S => coeff f S * coeff (fun z => signedPower s (g z)) S)
        ((1 / 2 : ℝ) ^ j) l) := by
    refine { step := ?_, total := ?_, tail := ?_ }
    · -- Consecutive retention probabilities differ by a factor of two.
      intro j _ i hi
      have nextRetention : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by
        rw [pow_succ]
        ring
      simp only [nextRetention]
      exact nu_step _ _ i (Nat.lt_succ_of_le hi)
    · -- The erasure estimate controls the total variation of every row.
      intro j _
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      have h1 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have variation := erasure hp hpq hsq h0 h1 f g k hf hg hk
      unfold HeatThinning.M
      simp only [one_pow, mul_one]
      refine variation.trans ?_
      have baseBound : 1 + 2 * ((1 : ℝ) / 2) ^ j ≤ Real.exp (2 * (1 / 2) ^ j) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) baseBound k).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      congr 1
      rw [one_div, inv_pow]
      field_simp
    · -- At retention one each level below d vanishes by the tail of f.
      intro i hi
      simp only [pow_zero]
      rw [nu_one]
      apply sum_eq_zero
      intro S _
      split_ifs with h
      · rw [ht S (h ▸ hi), zero_mul]
      · rfl
  have zeroMass := HeatThinning.thinning n d J (2 * (k : ℝ)) _ hdata
  simp only at zeroMass
  rw [nu_zero] at zeroMass
  exact zeroMass

end
end HeatCube
