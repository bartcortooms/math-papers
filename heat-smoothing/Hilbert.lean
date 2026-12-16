import Average
import Generator

/-! §5. Project onto lines, use the scalar inequalities, then apply finite rotation averaging. -/
namespace HeatCube
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- §5, Theorem 1, (2). A scalar projection commutes with the Walsh coefficient. -/
lemma proj_coeff (w : E) (f : Point n → E) (S : Finset (Fin n)) :
    ⟪w,vCoeff f S⟫ = coeff (fun x => ⟪w,f x⟫) S := by
  unfold vCoeff coeff mean
  simp_rw [real_inner_smul_right, inner_sum, real_inner_smul_right]
  rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intros
  ring

/-- §5, Theorem 1, (2). Projecting preserves the vanishing lower levels. -/
lemma proj_tail {d : ℕ} {f : Point n → E} (h : vTail d f) (w : E) :
    tail d (fun x => ⟪w,f x⟫) := by
  intro S hs
  rw [← proj_coeff, h S hs, inner_zero_right]

/-- §5, Theorem 1, (2). Projecting commutes with the heat multiplier. -/
lemma proj_heat (f : Point n → E) (w : E) (t : ℝ) :
    (fun x => ⟪w,vHeat t f x⟫) = heat t (fun x => ⟪w,f x⟫) := by
  funext x
  unfold vHeat heat
  rw [inner_sum]
  exact sum_congr rfl (fun S _ => by rw [real_inner_smul_right, proj_coeff]; ring)

/-- §5, Theorem 1, (2). Projecting commutes with the generator. -/
lemma proj_generator (f : Point n → E) (w : E) :
    (fun x => ⟪w,vGenerator f x⟫) = generator (fun x => ⟪w,f x⟫) := by
  funext x
  unfold vGenerator generator
  rw [inner_sum]
  exact sum_congr rfl (fun S _ => by rw [real_inner_smul_right, proj_coeff]; ring)

/-- §5, Theorem 1, (2). Convert all one-dimensional inequalities into the Hilbert moment inequality. -/
theorem lift_moment {p A B : ℝ} (hp : 0 < p) (u v : Point n → E) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ w : E, A * moment p (fun x => ⟪w,u x⟫) ≤ B * moment p (fun x => ⟪w,v x⟫)) :
    A * vMoment p u ≤ B * vMoment p v := by
  unfold vMoment mean
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ card_point_pos.le
  apply Rotation.compareNorms hp u v ha hb
  intro w
  have hw := h w
  unfold moment mean at hw
  rw [← mul_div_assoc, ← mul_div_assoc] at hw
  exact (div_le_div_iff_of_pos_right card_point_pos).mp hw

/-- §5, Theorem 1, (2). Heat decay for Hilbert-valued tails, in p-th powers. -/
theorem hilbertHeatBound : HilbertHeatBound := by
  intro H _ _ n d p t f hd hp ht hf
  rw [← one_mul (vMoment p (vHeat t f))]
  apply lift_moment (by linarith) _ _ zero_le_one (Real.exp_pos _).le
  intro w
  rw [one_mul, proj_heat]
  exact heatBound n d p t _ hd hp ht (proj_tail hf w)

/-- §5, Theorem 1, (2). Raise a comparison of norms to the p-th power. -/
lemma norm_equiv_power {p c x y : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c * x ^ (1 / p) ≤ y ^ (1 / p) ↔ c ^ p * x ≤ y := by
  rw [← Real.rpow_le_rpow_iff (by positivity : 0 ≤ c * x ^ (1 / p))
      (Real.rpow_nonneg hy _) hp, Real.mul_rpow hc (by positivity),
      ← Real.rpow_mul hx, ← Real.rpow_mul hy, one_div_mul_cancel hp.ne', Real.rpow_one,
      Real.rpow_one]

/-- §5, Theorem 1, (2). Lower bound for the Hilbert-valued generator norm. -/
theorem hilbertGeneratorBound : HilbertGeneratorBound := by
  intro H _ _ n d p f hd hp hf
  have hpos : 0 < p := by linarith
  have hd0 : 0 ≤ decay p d := by
    unfold decay
    have : 0 < p - 1 := by linarith
    positivity
  have hn : ∀ g : Point n → H, 0 ≤ vMoment p g :=
    fun g => mean_nonneg (fun _ => by positivity)
  rw [← decay_eq, norm_equiv_power hpos hd0 (hn _) (hn _), ← one_mul (vMoment p (vGenerator f))]
  apply lift_moment hpos _ _ (by positivity) zero_le_one
  intro w
  rw [one_mul, proj_generator, ← norm_equiv_power hpos hd0 (moment_nonneg _ _) (moment_nonneg _ _)]
  exact generatorBound n d p _ hd hp (proj_tail hf w)

#print axioms hilbertHeatBound
#print axioms hilbertGeneratorBound
end
end HeatCube
