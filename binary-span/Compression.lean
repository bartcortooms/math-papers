import Comparison
/-!
Rectangular restriction and the bilinear estimate for dyadic Schatten
norms. Both arguments reduce a matrix to its Gram matrix.
-/
namespace SharpSpan.Dyadic
open Matrix Finset
noncomputable section
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

private theorem rows (k : ℕ) (X : Matrix I J ℝ) (P : I → Prop) :
    sn k (cut (fun i _ => P i) X) ≤ sn k X := by
  induction k generalizing I J with
  | zero => exact cut_zero _ _
  | succ k ih =>
    let Y := cut (fun i _ => P i) X
    have eq : Y * Yᵀ = cut (fun i _ => P i) (X * Yᵀ) := by
      ext i j
      by_cases h : P i <;> simp [Y,cut,Matrix.mul_apply,h]
    have estimate : sn (k+1) Y ^ 2 ≤ sn (k+1) X * sn (k+1) Y := by
      rw [sq_succ,eq]
      exact (ih (X * Yᵀ) P).trans (product k X Y)
    change sn (k+1) Y ≤ _
    by_cases h : 0 < sn (k+1) Y
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact estimate) h
    · exact (le_of_not_gt h).trans (nn _ _)

/-- Any row and column projections can be imposed without cost. -/
theorem rectangle (k : ℕ) (X : Matrix I J ℝ) (P : I → Prop) (Q : J → Prop) :
    sn k (cut (fun i j => P i ∧ Q j) X) ≤ sn k X := by
  let Y := cut (fun i _ => P i) X
  have eq : cut (fun i j => P i ∧ Q j) X = (cut (fun j _ => Q j) Yᵀ)ᵀ := by
    ext i j
    by_cases p : P i <;> by_cases q : Q j <;> simp [Y,cut,p,q]
  rw [eq,trans]
  exact (rows k Yᵀ Q).trans ((trans k Y).le.trans (rows k X P))

private theorem bilinear_sq (X : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (hv : ∑ j, v j ^ 2 ≤ 1) :
    (∑ i, ∑ j, u i * X i j * v j) ^ 2 ≤ ∑ i, ∑ l, u i * (X*Xᵀ) i l * u l := by
  let z (j : J) := ∑ i, u i * X i j
  have lhs : (∑ i, ∑ j, u i * X i j * v j) = ∑ j, z j * v j := by
    simp only [z,sum_mul]
    exact sum_comm
  have rhs : (∑ j, z j ^ 2) = ∑ i, ∑ l, u i * (X*Xᵀ) i l * u l := by
    simp only [z,sq,Matrix.mul_apply,transpose_apply,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j _
    ring
  rw [lhs,← rhs]
  exact (sum_mul_sq_le_sq_mul_sq univ z v).trans
    (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hv)

/-- A bilinear test against vectors in the Euclidean unit balls is
bounded by every dyadic Schatten norm. -/
theorem bilinear (k : ℕ) (X : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ j, v j ^ 2 ≤ 1) :
    ∑ i, ∑ j, u i * X i j * v j ≤ sn k X := by
  induction k generalizing I J with
  | zero =>
    let F : Matrix I J ℝ := Matrix.of fun i j => u i * v j
    have sm : sn 0 F ≤ 1 := by
      apply (pow_le_pow_iff_left₀ (nn _ _) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq_zero,gram_trace,Fintype.sum_prod_type,one_pow]
      simp only [F,of_apply,← sq,mul_pow,← mul_sum,← sum_mul]
      exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) hv).trans hu
    have key := (cs X F).trans (mul_le_of_le_one_right (nn _ _) sm)
    rw [gram_trace,Fintype.sum_prod_type] at key
    simpa only [F,of_apply,mul_left_comm,mul_assoc,mul_comm] using key
  | succ k ih =>
    by_cases pos : 0 ≤ ∑ i, ∑ j, u i * X i j * v j
    · apply (pow_le_pow_iff_left₀ pos (nn _ _) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq_succ]
      exact (bilinear_sq X u v hv).trans (ih (X*Xᵀ) u u hu hu)
    · exact (lt_of_not_ge pos).le.trans (nn _ _)

#print axioms rectangle
#print axioms bilinear

end
end SharpSpan.Dyadic
