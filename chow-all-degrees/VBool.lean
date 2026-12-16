import VTarget
import UCoins
import UBoolRound

/-! Double the signed discrepancy before rounding. Doubling the residual
uses half the available precision, leaving the other half for rounding. -/
namespace Hierarchy
noncomputable section
open Finset

theorem strong_conclusion : StrongConclusion := by
  intro d μ N hw
  obtain ⟨ι, _, _, p, D, R, hp, ha, hr, hm, hs⟩ := hw
  obtain ⟨κ, _, _, F, hF⟩ := coins_full d N
  have hab (z : ℝ) : |2*z| = 2*|z| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine Rounding.round_at (d := d) (N := N) (μ := 2*μ)
    (D := fun x => 2 * D x) (R := fun x => 2 * R x) 2 hp ?_ ?_ ?_ ?_ F hF
  · intro x
    change |2 * D x| ≤ 2 ∧ (2 * D x ≠ 0 → 0 < p x * (2 * D x))
    rw [hab]
    constructor
    · linarith only [(ha x).1]
    · intro hx
      have h := (ha x).2 (right_ne_zero_of_mul hx)
      linarith only [h]
  · intro S hS
    have he (f : Cube ι → ℝ) :
        moment (fun x => 2 * f x) S = 2 * moment f S := by
      simp only [moment, avg, mul_assoc, ← mul_sum, mul_div_assoc]
    rw [he, he, hr.2 S hS]
  · simp only [hab, avg, ← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  · intro x
    change |2 * R x| ≤ eps N / 2
    rw [hab]
    linarith only [hs x]

#print axioms Hierarchy.strong_conclusion

end
end Hierarchy
