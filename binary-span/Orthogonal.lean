import Dyadic

/-!
Two estimates for the comparison kernel in Euclidean coordinates.
The columns of X are orthogonal with squared lengths d, while the
columns of Y are orthonormal. No hypothesis on their row counts is used.
-/
namespace SharpSpan.Dyadic
open Matrix Finset
noncomputable section

variable {I J F : Type} [Fintype I] [Fintype J] [Fintype F] [DecidableEq F]

/-- Rotate the sixteenth moment to the common column space. -/
theorem diagonal_cost (X : Matrix I F ℝ) (Y : Matrix J F ℝ) (d : F → ℝ)
    (hx : Xᵀ*X = Matrix.diagonal d) (hy : Yᵀ*Y = 1) :
    sn 3 (X*Yᵀ)^16 = ∑ i, d i ^ 8 := by
  have gram : (X*Yᵀ)*(X*Yᵀ)ᵀ = X*Xᵀ := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc X Yᵀ Y,hy,Matrix.mul_one]
  rw [show (16:ℕ) = 2^(3+1) by decide,powers,gram,cycle,hx]
  simp only [moment,diagonal_mul_diagonal,trace_diagonal]
  apply sum_congr rfl
  intro i _
  ring

/-- The bilinear pairing with the kernel is bounded by the arithmetic
mean of the squared vector lengths when each squared column length is
at most one. -/
theorem orthogonal_pair (X : Matrix I F ℝ) (Y : Matrix J F ℝ) (d : F → ℝ)
    (hx : Xᵀ*X = Matrix.diagonal d) (hy : Yᵀ*Y = 1) (hd : ∀ i, d i ≤ 1)
    (u : I → ℝ) (v : J → ℝ) :
    (∑ i, ∑ j, u i * (X*Yᵀ) i j * v j) ≤ ((∑ i, u i ^ 2) + ∑ j, v j ^ 2) / 2 := by
  let x := fun k i => X i k
  let y := fun k j => Y j k
  let a := fun k => pair (fun _ => 1) v (y k)
  let f := expand x a
  have gx (k l : F) : pair (fun _ => 1) (x k) (x l) = if k = l then d k else 0 := by
    simpa only [pair,x,one_mul,Matrix.mul_apply,transpose_apply,diagonal_apply] using
      congrArg (fun M : Matrix F F ℝ => M k l) hx
  have gy (k l : F) : pair (fun _ => 1) (y k) (y l) = if k = l then 1 else 0 := by
    simpa only [pair,y,one_mul,Matrix.mul_apply,transpose_apply,Matrix.one_apply] using
      congrArg (fun M : Matrix F F ℝ => M k l) hy
  have proj : (∑ k, a k ^ 2) ≤ ∑ j, v j ^ 2 := by
    have b := bessel (fun _ => 1) v (fun _ => zero_le_one) y 1 zero_lt_one gy
    simpa only [a,pair,one_mul,sq] using b
  have bound : (∑ i, f i ^ 2) ≤ ∑ j, v j ^ 2 := by
    calc
      _ = ∑ k, d k * a k ^ 2 := by
        simpa only [f,pair,one_mul,sq] using SharpSpan.moment (fun _ => 1) x d a gx
      _ ≤ ∑ k, a k ^ 2 := sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) (hd k)
      _ ≤ _ := proj
  have eq (i : I) : (∑ j, u i * (X*Yᵀ) i j * v j) = u i * f i := by
    simp only [f,expand,x,a,y,pair,Matrix.mul_apply,transpose_apply,one_mul,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  simp only [eq]
  have le : 2 * (∑ i, u i * f i) ≤ (∑ i, u i ^ 2) + ∑ i, f i ^ 2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [sq_nonneg (u i - f i)]
  linarith only [le,bound]

#print axioms diagonal_cost
#print axioms orthogonal_pair

end
end SharpSpan.Dyadic
