import QFeatureTarget

/-! Quadratics in disjoint groups of variables. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Joint

variable {ι κ θ : Type} {P Q : Cube ι → Cube κ → ℝ}

theorem plus (hP : paired P) (hQ : paired Q) :
    paired (fun x y => P x y + Q x y) :=
  Poly.add hP hQ

theorem scalar (c : ℝ) (hP : paired P) :
    paired (fun x y => c * P x y) :=
  Poly.scale c hP

theorem sum_poly [Fintype θ] (A : θ → Cube ι → Cube κ → ℝ)
    (hA : ∀ i, paired (A i)) : paired (fun x y => ∑ i, A i x y) := by
  suffices h : ∀ s : Finset θ, paired (fun x y => ∑ i ∈ s, A i x y) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h : paired (fun _ : Cube ι => fun _ : Cube κ => (0:ℝ)) := by
      simpa only [zero_mul] using
        (Poly.scale 0 (Poly.basic (ι := ι ⊕ κ) none none))
    simpa using h
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact plus (hA i) ih

theorem tail_poly {q : Cube κ → ℝ} (h : Poly q) :
    paired (fun _x : Cube ι => fun y => q y) := by
  induction h with
  | basic i j =>
    have h := Poly.basic (ι := ι ⊕ κ) (i.map Sum.inr) (j.map Sum.inr)
    cases i <;> cases j <;> exact h
  | add _ _ h₁ h₂ => exact plus h₁ h₂
  | scale c _ h => exact scalar c h

theorem head_one (i j : Option ι) :
    paired (fun (x : Cube ι) (_ : Cube κ) => coord x i * coord x j) := by
  have h := Poly.basic (ι := ι ⊕ κ) (i.map Sum.inl) (j.map Sum.inl)
  cases i <;> cases j <;> exact h

theorem mixed (i : Option ι) (j : κ) :
    paired (fun (x : Cube ι) (y : Cube κ) => coord x i * bit (y j)) := by
  have h := Poly.basic (ι := ι ⊕ κ) (i.map Sum.inl) (some (.inr j))
  cases i <;> exact h

theorem bilinear [Fintype ι] [Fintype κ] (a : Option ι → ℝ) (r : κ → ℝ) :
    paired (fun x y => aff a x * lin r y) := by
  have h := sum_poly (fun (i : Option ι) (x : Cube ι) (y : Cube κ) =>
    ∑ j : κ, (a i * r j) * (coord x i * bit (y j)))
    (fun i => sum_poly (fun j x y => (a i * r j) * (coord x i * bit (y j)))
      (fun j => scalar _ (mixed i j)))
  convert h using 1
  funext x y
  rw [aff, lin, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm (a i) (coord x i) (r j) (bit (y j))

theorem real_coord (x : Cube ι) (i : Option ι) : (icoord x i:ℝ) = coord x i := by
  cases i <;> simp [icoord, coord, bit, Option.elim]
theorem real_aff [Fintype ι] (A : Option ι → ℤ) (x : Cube ι) :
    (iaff A x:ℝ) = aff (fun i => (A i:ℝ)) x := by
  simp [iaff, aff, real_coord]
def iline [Fintype κ] (k : κ → ℤ) (y : Cube κ) : ℤ := ∑ j, k j * zi (y j)
theorem real_line [Fintype κ] (k : κ → ℤ) (y : Cube κ) :
    (iline k y:ℝ) = lin (fun j => (k j:ℝ)) y := by
  simp [iline, lin, bit]
theorem size_one [Fintype κ] (k : κ → ℤ) : 1 ≤ vecSize k :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
theorem bound_zi (b : Bool) : |(zi b:ℝ)| = 1 := by cases b <;> norm_num [zi]
theorem bound_aff [Fintype ι] (A : Option ι → ℤ) (x : Cube ι) :
    |(iaff A x:ℝ)| ≤ vecSize A := by
  simp only [iaff, Int.cast_sum, Int.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_add_of_nonneg_of_le zero_le_one
  refine sum_le_sum fun i _ => ?_
  have h : |(icoord x i:ℝ)| = 1 := by cases i <;> simp [icoord, Option.elim, bound_zi]
  rw [abs_mul, h, mul_one]
theorem bound_line [Fintype κ] (a : κ → ℤ) (y : Cube κ) :
    |(iline a y:ℝ)| ≤ vecSize a := by
  simp only [iline, Int.cast_sum, Int.cast_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, bound_zi, mul_one]
  exact le_add_of_nonneg_left zero_le_one

end Joint
end
end Chow.Q
