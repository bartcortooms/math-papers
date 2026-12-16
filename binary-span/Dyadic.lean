import SharpSpan
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Sqrt

/-!
Dyadic Schatten norms of real matrices via trace moments. Index 0
denotes p = 2 and each successor doubles p. We prove product and sum
inequalities using only trace cyclicity and scalar Cauchy-Schwarz.
-/
namespace SharpSpan.Dyadic
open Matrix Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def moment : ℕ → Matrix I I ℝ → ℝ
  | 0, A => A.trace
  | k+1, A => moment k (A * A)

theorem cycle (k : ℕ) (X : Matrix I J ℝ) (Y : Matrix J I ℝ) :
    moment k (X*Y) = moment k (Y*X) := by
  induction k generalizing X Y with
  | zero => exact trace_mul_comm X Y
  | succ k ih =>
    rw [moment,moment]
    simpa only [Matrix.mul_assoc] using ih X (Y*X*Y)

theorem gram_trace (X Y : Matrix I J ℝ) :
    (X*Yᵀ).trace = ∑ z : I × J, X z.1 z.2 * Y z.1 z.2 := by
  simp [trace, Matrix.diag_apply, Matrix.mul_apply,Fintype.sum_prod_type]

def sn (k : ℕ) {M N : Type} [Fintype M] [Fintype N] (X : Matrix M N ℝ) : ℝ :=
  match k with
  | 0 => Real.sqrt (X * Xᵀ).trace
  | k+1 => Real.sqrt (sn k (X * Xᵀ))

theorem nn (k : ℕ) (X : Matrix I J ℝ) : 0 ≤ sn k X := by
  cases k <;> rw [sn] <;> exact Real.sqrt_nonneg _

theorem sq_zero (X : Matrix I J ℝ) : sn 0 X ^ 2 = (X*Xᵀ).trace := by
  rw [sn, Real.sq_sqrt]
  rw [gram_trace]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_succ (k : ℕ) (X : Matrix I J ℝ) : sn (k+1) X ^ 2 = sn k (X*Xᵀ) := by
  rw [sn, Real.sq_sqrt (nn _ _)]

theorem powers (k : ℕ) (X : Matrix I J ℝ) :
    sn k X ^ (2^(k+1)) = moment k (X*Xᵀ) := by
  induction k generalizing I J with
  | zero => simpa [moment] using sq_zero X
  | succ k ih =>
    rw [pow_succ' 2 (k+1),pow_mul,sq_succ,ih,transpose_mul,transpose_transpose,moment]

theorem trans (k : ℕ) (X : Matrix I J ℝ) : sn k Xᵀ = sn k X := by
  apply (pow_left_inj₀ (nn _ _) (nn _ _) (by positivity : 2^(k+1) ≠ (0:ℕ))).mp
  rw [powers,powers,transpose_transpose,cycle]

theorem cs (X Y : Matrix I J ℝ) : (X*Yᵀ).trace ≤ sn 0 X * sn 0 Y := by
  rw [sn,sn,gram_trace,gram_trace,gram_trace]
  simpa only [sq] using Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun z : I × J => X z.1 z.2) (fun z : I × J => Y z.1 z.2)

private theorem gram_cycle (k : ℕ) (X Y : Matrix I J ℝ) :
    moment k ((X*Yᵀ)*(X*Yᵀ)ᵀ) = moment k ((Xᵀ*X)*(Yᵀ*Y)) := by
  rw [transpose_mul,transpose_transpose]
  simpa only [Matrix.mul_assoc] using cycle k (X*Yᵀ*Y) Xᵀ

theorem sq_right (k : ℕ) (X : Matrix I J ℝ) : sn (k+1) X ^ 2 = sn k (Xᵀ*X) := by
  rw [← trans (k+1) X,sq_succ,transpose_transpose]

def ProductBound (k : ℕ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (X Y : Matrix I J ℝ),
    sn k (X*Yᵀ) ≤ sn (k+1) X * sn (k+1) Y

theorem both (k : ℕ) :
    ProductBound k ∧ ∀ (I : Type) [Fintype I] (Z : Matrix I I ℝ),
      moment (k+1) Z ≤ sn k Z ^ (2^(k+1)) := by
  induction k with
  | zero =>
    constructor
    · intro I J _ _ X Y
      apply (pow_le_pow_iff_left₀ (nn _ _) (mul_nonneg (nn _ _) (nn _ _))
        (by decide : (2:ℕ) ≠ 0)).mp
      rw [mul_pow,sq_right,sq_right]
      have h := cs (Xᵀ*X) (Yᵀ*Y)
      rw [transpose_mul,transpose_transpose] at h
      rw [show (2:ℕ) = 2^(0+1) by decide,powers,gram_cycle]
      exact h
    · intro I _ Z
      have h := cs Z Zᵀ
      rw [transpose_transpose,trans,← sq] at h
      exact h
  | succ k ih =>
    obtain ⟨prod,bd⟩ := ih
    constructor
    · intro I J _ _ X Y
      apply (pow_le_pow_iff_left₀ (nn _ _) (mul_nonneg (nn _ _) (nn _ _))
        (by positivity : 2^(k+1+1) ≠ (0:ℕ))).mp
      rw [powers,gram_cycle,mul_pow,pow_succ' 2 (k+1),pow_mul,pow_mul,sq_right,sq_right]
      apply (bd _ _).trans
      rw [← mul_pow]
      have h := prod _ _ (Xᵀ*X) (Yᵀ*Y)
      rw [transpose_mul,transpose_transpose] at h
      exact pow_le_pow_left₀ (nn _ _) h _
    · intro I _ Z
      rw [moment,pow_succ' 2 (k+1),pow_mul]
      apply (bd _ _).trans
      have h := prod _ _ Z Zᵀ
      rw [transpose_transpose,trans,← sq] at h
      exact pow_le_pow_left₀ (nn _ _) h _

theorem product (k : ℕ) (X Y : Matrix I J ℝ) :
    sn k (X*Yᵀ) ≤ sn (k+1) X * sn (k+1) Y := (both k).1 _ _ X Y

theorem triangle (k : ℕ) (X Y : Matrix I J ℝ) : sn k (X+Y) ≤ sn k X + sn k Y := by
  induction k generalizing I J with
  | zero =>
    apply (pow_le_pow_iff_left₀ (nn _ _) (add_nonneg (nn _ _) (nn _ _))
      (by decide : (2:ℕ) ≠ 0)).mp
    rw [sq_zero,transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      trace_add,trace_add,trace_add,add_sq,sq_zero,sq_zero]
    linarith only [cs X Y,cs Y X]
  | succ k ih =>
    apply (pow_le_pow_iff_left₀ (nn _ _) (add_nonneg (nn _ _) (nn _ _))
      (by decide : (2:ℕ) ≠ 0)).mp
    rw [sq_succ,transpose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      add_sq,sq_succ,sq_succ]
    apply (ih _ _).trans
    apply (add_le_add (ih _ _) (ih _ _)).trans
    linarith only [product k X Y, product k Y X]

#print axioms triangle

end
end SharpSpan.Dyadic
