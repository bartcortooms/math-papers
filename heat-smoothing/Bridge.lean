import StandardStatement
import HeatFlow

open HeatCube

/-- §1, Theorem 1, (2). The finite-sum norm estimate, obtained by taking the p-th root of heatBound. -/
theorem standardHeatBound : StandardHeatBound := by
  intro n d p t f hp hd ht χ fHat heatAt lp htail
  have hp0 : 0 < p := by linarith
  -- Point n abbreviates Fin n → Bool, and χ is definitionally walsh.
  have hCoeff (S : Finset (Fin n)) : coeff f S = fHat S := by
    unfold coeff mean
    rw [card_point]
    rfl
  have hTail : tail d f := fun S hs => (hCoeff S).trans (htail S hs)
  have hHeat : heat t f = heatAt := by
    funext x
    unfold heat
    simp only [hCoeff]
    rfl
  have hNorm (g : Point n → ℝ) : lp g = moment p g ^ (1 / p) := by
    unfold moment mean
    rw [card_point]
    rfl
  have hPos (g : Point n → ℝ) : 0 ≤ moment p g :=
    mean_nonneg fun x => Real.rpow_nonneg (abs_nonneg (g x)) p
  have h := Real.rpow_le_rpow (hPos (heat t f))
    (HeatCube.heatBound n d p t f hd hp ht hTail) (by positivity : 0 ≤ 1 / p)
  have hRate : -(4 * (p - 1) / p) * rate d * t * (1 / p) =
      -((p - 1) / (256 * p^2)) * d * t / (1 + (Nat.log 2 d : ℝ))^2 := by
    unfold rate
    rw [add_comm (1 : ℝ) (Nat.log 2 d : ℝ)]
    field_simp
    ring
  rw [Real.mul_rpow (Real.exp_pos _).le (hPos f), ← Real.exp_mul, hRate] at h
  rw [← hHeat, hNorm, hNorm]
  exact h
