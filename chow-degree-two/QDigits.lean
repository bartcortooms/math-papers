import QResidual

/-! Digital coordinates for the score, with a bound on the product of
their ranges. The head coordinates include the constant and linear terms. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Joint

variable {ι κ : Type} {L s : ℕ} {S : Finset (Cube ι)} {D : Cube ι → ℕ}
    {a : κ → Option ι → ℝ} {t : ℝ} (E : ↥S → Entry ι κ)

abbrev Digits := (Option ι × Option ι) ⊕ Σ i : ↥S, Fin (E i).n

variable [Fintype ι] [Fintype κ]

def coeff (u : Option ι × Option ι → ℝ) (t : ℝ) : Digits E → ℝ :=
  Sum.elim (fun p => u p / t) (fun p => (E p.1).v p.2 / den E p.1)

def box : Digits E → ℝ :=
  Sum.elim (fun _ => 1) (fun p => vecSize (E p.1).A * vecSize ((E p.1).k p.2))

def digit (x : Cube ι) (y : Cube κ) : Digits E → ℤ :=
  Sum.elim (fun p => icoord x p.1 * icoord x p.2)
    (fun p => iaff (E p.1).A x * iline ((E p.1).k p.2) y)

theorem box_ge (j : Digits E) : 1 ≤ box E j := by
  cases j with
  | inl p => exact le_rfl
  | inr p => exact one_le_mul_of_one_le_of_one_le (size_one _) (size_one _)

theorem digit_bound (x : Cube ι) (y : Cube κ) (j : Digits E) :
    |(digit E x y j:ℝ)| ≤ box E j := by
  cases j with
  | inl p =>
    have h (i : Option ι) : |(icoord x i:ℝ)| = 1 := by cases i <;> simp [icoord, bound_zi]
    simp [digit, box, abs_mul, h]
  | inr p =>
    simp only [digit, box, Sum.elim_inr, Int.cast_mul, abs_mul]
    exact mul_le_mul (bound_aff _ _) (bound_line _ _) (abs_nonneg _) (zero_le_one.trans (size_one _))

theorem digit_poly (j : Digits E) : paired (fun x y => (digit E x y j:ℝ)) := by
  cases j with
  | inl p =>
    simp only [digit, Sum.elim_inl, Int.cast_mul, real_coord]
    exact head_one _ _
  | inr p =>
    simp only [digit, Sum.elim_inr, Int.cast_mul, real_aff, real_line]
    exact bilinear _ _

theorem box_bound (h : ∀ i, Good L D a t i (E i)) :
    (∏ j, box E j) ≤ ∏ i : ↥S, rowCost L (Fintype.card ι) (D i) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [box, Sum.elim_inl, Sum.elim_inr, prod_const_one, one_mul]
  refine prod_le_prod ?_ ?_
  · intro i _
    exact prod_nonneg fun j _ => zero_le_one.trans (box_ge E (Sum.inr ⟨i,j⟩))
  · intro i _
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul (power_bound E h i (zero_le_one.trans (size_one _)) le_rfl (h i).number)
      (h i).width (prod_nonneg fun _ _ => zero_le_one.trans (size_one _)) (by unfold radius; positivity)

theorem identity (h : ∀ i, Good L D a t i (E i)) (u : Option ι × Option ι → ℝ)
    (q : Cube κ → ℝ) (x : Cube ι) (hx : hull S x) (y : Cube κ) :
    model u a q x y / t = residual E q t x y + ∑ j, (digit E x y j:ℝ) * coeff E u t j := by
  have hh : (∑ p : Option ι × Option ι, (digit E x y (Sum.inl p):ℝ) *
      coeff E u t (Sum.inl p)) = headPart u x / t := by
    rw [headPart, sum_div]
    refine sum_congr rfl fun p _ => ?_
    simp only [digit, coeff, Sum.elim_inl, Int.cast_mul, real_coord]
    ring
  have he (i : ↥S) : (∑ l : Fin (E i).n, (digit E x y (Sum.inr ⟨i,l⟩):ℝ) *
      coeff E u t (Sum.inr ⟨i,l⟩)) =
      alpha E i x * ∑ l, (iline ((E i).k l) y:ℝ) * (E i).v l := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [digit, coeff, Sum.elim_inr, Int.cast_mul, alpha]
    ring
  rw [model, add_div, add_div, slope_sum E h x hx, residual,
    Fintype.sum_sum_type, Fintype.sum_sigma, hh]
  simp only [he, mul_add, sum_add_distrib]
  ring

end Joint
end
end Chow.Q
