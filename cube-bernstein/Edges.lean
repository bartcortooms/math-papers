import ExpectedCube
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparison of the nonlinear Laplacian pairing with an ordinary
Dirichlet form. The two orientations of each cube edge are kept throughout. -/
namespace CubeBernstein
open Finset ComplexConjugate
noncomputable section

/-- The two radial multipliers may be arbitrary nonnegative numbers
ordered in the same way as the two radii. -/
private theorem ordered_edge (u v : ℂ) (R S : ℝ)
    (hv : ‖v‖ ≤ ‖u‖) (hS : 0 ≤ S) (hSR : S ≤ R) :
    ‖(R:ℂ)^2 * u - (S:ℂ)^2 * v‖ * ‖u - v‖ ≤
      4 * ‖(R:ℂ) * u - (S:ℂ) * v‖^2 := by
  have hR := hS.trans hSR
  let U := (R:ℂ) * u
  let V := (S:ℂ) * v
  have hu' : ‖U‖ = R * ‖u‖ := by
    unfold U
    rw [Complex.norm_mul, Complex.norm_of_nonneg hR]
  have hv' : ‖V‖ = S * ‖v‖ := by
    unfold V
    rw [Complex.norm_mul, Complex.norm_of_nonneg hS]
  have he : (R - S) * ‖v‖ ≤ ‖U - V‖ := by
    refine le_trans ?_ (norm_sub_norm_le U V)
    rw [hu', hv', sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hv hR) le_rfl
  have h₁ : R * ‖u - v‖ ≤ 2 * ‖U - V‖ := by
    calc
      _ = ‖(R:ℂ) * (u - v)‖ := by rw [Complex.norm_mul, Complex.norm_of_nonneg hR]
      _ = ‖(U - V) - ((R-S:ℝ):ℂ) * v‖ := by
        unfold U V
        rw [Complex.ofReal_sub]
        congr 1
        ring
      _ ≤ ‖U - V‖ + ‖((R-S:ℝ):ℂ) * v‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [Complex.norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hSR), two_mul]
        exact add_le_add le_rfl he
  have h₂ : ‖(R:ℂ)^2 * u - (S:ℂ)^2 * v‖ ≤ 2 * R * ‖U - V‖ := by
    calc
      _ = ‖(R:ℂ) * (U - V) + ((R-S:ℝ):ℂ) * V‖ := by
        unfold U V
        rw [Complex.ofReal_sub]
        congr 1
        ring
      _ ≤ ‖(R:ℂ) * (U - V)‖ + ‖((R-S:ℝ):ℂ) * V‖ := norm_add_le _ _
      _ = R * ‖U - V‖ + S * ((R-S) * ‖v‖) := by
        rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_of_nonneg hR,
          Complex.norm_of_nonneg (sub_nonneg.mpr hSR), hv']
        ring
      _ ≤ _ := by
        rw [mul_assoc, two_mul]
        exact add_le_add le_rfl (mul_le_mul hSR he
          (mul_nonneg (sub_nonneg.mpr hSR) (norm_nonneg v)) hR)
  calc
    _ ≤ 2 * R * ‖U - V‖ * ‖u - v‖ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
    _ = 2 * ‖U - V‖ * (R * ‖u - v‖) := by ring
    _ ≤ 2 * ‖U - V‖ * (2 * ‖U - V‖) :=
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = 4 * ‖U - V‖^2 := by ring

private theorem edge (r : ℕ) (u v : ℂ) :
    ‖conj ((‖u‖:ℂ)^(4*r) * u - (‖v‖:ℂ)^(4*r) * v) * (u-v)‖ ≤
      4 * ‖(‖u‖:ℂ)^(2*r) * u - (‖v‖:ℂ)^(2*r) * v‖^2 := by
  rw [Complex.norm_mul, Complex.norm_conj, show 4*r = 2*r*2 by omega,
    pow_mul (‖u‖:ℂ) (2*r) 2, pow_mul (‖v‖:ℂ) (2*r) 2]
  have ordered (z w : ℂ) (h : ‖w‖ ≤ ‖z‖) := ordered_edge z w (‖z‖^(2*r)) (‖w‖^(2*r))
    h (pow_nonneg (norm_nonneg w) _) (pow_le_pow_left₀ (norm_nonneg w) h _)
  rcases le_total ‖v‖ ‖u‖ with hv|hu
  · simpa only [Complex.ofReal_pow] using ordered u v hv
  · rw [norm_sub_rev, norm_sub_rev u v]
    conv_rhs => rw [norm_sub_rev]
    simpa only [Complex.ofReal_pow] using ordered v u hu

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem orient (G F : Point I → ℂ) :
    (4:ℂ) * (∑ x, conj (G x) * lap F x) =
      ∑ i, ∑ x, conj (G x - G (change x i)) * (F x - F (change x i)) := by
  simp only [lap, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hi (x : Point I) : change (change x i) i = x := by
    funext j
    by_cases h : i = j <;> simp [change, h]
  let e : Point I ≃ Point I :=
    ⟨fun x => change x i, fun x => change x i, hi, hi⟩
  let E (x : Point I) := conj (G x) * (F x - F (change x i))
  have flip : (∑ x, E (change x i)) = ∑ x, E x := Equiv.sum_comp e E
  calc
    _ = ∑ x, (E x + E x) := by
      apply sum_congr rfl
      intro x _
      unfold E
      ring
    _ = ∑ x, (E x + E (change x i)) := by rw [sum_add_distrib, sum_add_distrib, flip]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      unfold E
      rw [hi, map_sub]
      ring

private theorem energy (U : Point I → ℂ) :
    4 * ‖∑ x, conj (U x) * lap U x‖ =
      ∑ i, ∑ x, ‖U x - U (change x i)‖^2 := by
  rw [← Complex.norm_ofNat 4, ← Complex.norm_mul, orient]
  have h (z : ℂ) : conj z * z = ((‖z‖^2 : ℝ):ℂ) := by
    rw [Complex.ofReal_pow, Complex.conj_mul']
  simp only [h, ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem compare (r : ℕ) (f : Point I → ℂ) :
    ‖pairing r f (lap f)‖ ≤ 4 * ‖∑ x, conj (polarPower r f x) * lap (polarPower r f) x‖ := by
  rw [energy]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  conv_lhs => rw [← Complex.norm_ofNat 4, ← Complex.norm_mul, pairing, orient]
  simp only [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => edge r (f x) (f (change x i)))

#print axioms compare

end
end CubeBernstein
