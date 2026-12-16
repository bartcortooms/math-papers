import Dyadic

/-!
For nested row supports, split the Gram matrix between two masks on
row scores. Assigning ties to one mask avoids a diagonal correction.
-/
namespace SharpSpan.Dyadic
open Matrix Finset
noncomputable section
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def cut (R : I → J → Prop) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j => if R i j then X i j else 0

def Nested (R : I → J → Prop) (a : I → ℝ) :=
  ∀ i j, a i ≤ a j → ∀ k, R i k → R j k

omit [Fintype I] in
/-- At each row pair only the smaller support needs masking. -/
theorem gram_split {R : I → J → Prop} {a : I → ℝ}
    (h : Nested R a) (X : Matrix I J ℝ) :
    cut R X * (cut R X)ᵀ =
      cut (fun i j => a j < a i) (X * (cut R X)ᵀ) +
      cut (fun i j => a i ≤ a j) (cut R X * Xᵀ) := by
  ext i j
  simp only [Matrix.add_apply,cut,of_apply,Matrix.mul_apply,transpose_apply]
  by_cases le : a i ≤ a j
  · rw [if_neg (not_lt.mpr le),if_pos le,zero_add]
    apply sum_congr rfl
    intro k _
    by_cases q : R i k
    · simp [q,h i j le k q]
    · simp [q]
  · have lt := lt_of_not_ge le
    rw [if_pos lt,if_neg le,add_zero]
    apply sum_congr rfl
    intro k _
    by_cases q : R j k
    · simp [q,h j i lt.le k q]
    · simp [q]

theorem cut_zero (R : I → J → Prop) (X : Matrix I J ℝ) :
    sn 0 (cut R X) ≤ sn 0 X := by
  apply (pow_le_pow_iff_left₀ (nn _ _) (nn _ _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [sq_zero,sq_zero,gram_trace,gram_trace]
  apply sum_le_sum
  intro z _
  by_cases q : R z.1 z.2
  · simp [cut,q]
  · simp [cut,q,mul_self_nonneg]

/-- At p = 2^(k+1), the comparison cost is at most 2^k. -/
theorem nested_bound (k : ℕ) {R : I → J → Prop} {a : I → ℝ}
    (h : Nested R a) (X : Matrix I J ℝ) : sn k (cut R X) ≤ 2^k * sn k X := by
  induction k generalizing I J with
  | zero => simpa using cut_zero R X
  | succ k ih =>
    let Y := cut R X
    have left : Nested (fun i j => a j < a i) a :=
      fun _ _ le _ lt => lt.trans_le le
    have right : Nested (fun i j => a i ≤ a j) (fun i => -a i) :=
      fun _ _ le _ le' => (neg_le_neg_iff.mp le).trans le'
    have h1 := (ih left (X*Yᵀ)).trans
      (mul_le_mul_of_nonneg_left (product k X Y) (by positivity))
    have h2 := (ih right (Y*Xᵀ)).trans
      (mul_le_mul_of_nonneg_left (product k Y X) (by positivity))
    have bound : sn (k+1) Y ^ 2 ≤ 2^(k+1) * sn (k+1) X * sn (k+1) Y := by
      rw [sq_succ,show Y*Yᵀ = _ from gram_split h X]
      apply (triangle k _ _).trans
      exact (add_le_add h1 h2).trans (by ring_nf; exact le_rfl)
    change sn (k+1) Y ≤ _
    by_cases pos : 0 < sn (k+1) Y
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact bound) pos
    · exact (le_of_not_gt pos).trans (mul_nonneg (by positivity) (nn _ _))

theorem comparison (k : ℕ) (a : I → ℝ) (b : J → ℝ) (X : Matrix I J ℝ) :
    sn k (cut (fun i j => b j < a i) X) ≤ 2^k * sn k X ∧
    sn k (cut (fun i j => a i ≤ b j) X) ≤ 2^k * sn k X :=
  ⟨nested_bound (R := fun i j => b j < a i) (a := a) k (fun _ _ le _ lt => lt.trans_le le) X,
   nested_bound (R := fun i j => a i ≤ b j) (a := fun i => -a i) k (fun _ _ le _ le' =>
     (neg_le_neg_iff.mp le).trans le') X⟩

theorem comparison16 (a : I → ℝ) (b : J → ℝ) (X : Matrix I J ℝ) :
    sn 3 (cut (fun i j => b j < a i) X) ≤ 8 * sn 3 X ∧
    sn 3 (cut (fun i j => a i ≤ b j) X) ≤ 8 * sn 3 X := by
  simpa only [show (2:ℝ)^3 = 8 by norm_num] using comparison 3 a b X

#print axioms comparison
#print axioms comparison16

end
end SharpSpan.Dyadic
