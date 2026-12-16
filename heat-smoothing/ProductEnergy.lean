import ReplicaCompare
import ReplicaThin
import ReplicaParams

/-!
# Energy of the signed power on product spaces

This proves the product extension in `products.md` §3 of `heat.tex` §1 (3)
(`energy`), using the abstract sample law and level decomposition of
`ExpectedProduct`. As in the cube proof in §4, project the signed power `H`
onto low degrees and pair a power of this projection with the smoothed tail.
Thinning bounds this pairing from above, and the two-point comparison
bounds it from below.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Product counterpart of §1 (3) (`energy`), proved by the comparison in §4.
For a real `d`-tail, the energy of its signed power of order `p/2` is at least
`2⁻¹⁸ d / L(d)²` times its moment of order `p`. Only the positive-moment
case requires normalization. -/
theorem productEnergyBound : ProductEnergyBound := by
  intro Ω n m d p M f hd hp hf ht
  let H := fun a x => signedPower (p/2) (f a x)
  let R := M.law.avg (fun a => moment p (f a))
  have hH : H ∈ M.H := M.half f hf
  have hMoment : dot M.law H H = R := by simp only [dot, H, R, ← sq, signedPower_sq, moment]
  change _ * R ≤ energyAt M H
  by_cases hR : 0 < R
  · by_contra! hSmallEnergy
    rw [← div_lt_iff₀ hR] at hSmallEnergy
    -- Choose parameters for the energy divided by the original moment.
    obtain ⟨J,k,hBudget⟩ := chooseParams hd hSmallEnergy
    obtain ⟨g,hg,hDegree,hNorm,hDistance⟩ := proj hH k
    rw [hMoment] at hNorm
    -- Apply the two estimates at the same selector noise and to the same test g.
    have hUpper := testUpper J hp hf hg ht hDegree hNorm hR
    have hLower := testLower hp hf hg hNorm (δ := (1/2)^J) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    -- Restore the moment factor before comparing with the unnormalized bounds.
    have hScaledBudget := mul_lt_mul_of_pos_right hBudget hR
    rw [add_mul, add_mul, mul_assoc (2 * _), div_mul_cancel₀ _ hR.ne',
      mul_assoc 128, div_mul_eq_mul_div, div_mul_cancel₀ _ hR.ne'] at hScaledBudget
    dsimp only at hLower
    unfold R at hScaledBudget
    unfold H at hScaledBudget hDistance
    linarith only [hUpper, hLower, hDistance, hScaledBudget]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hR)).trans (energyPos hH)
#print axioms productEnergyBound
end
end HeatCube.Replicas
