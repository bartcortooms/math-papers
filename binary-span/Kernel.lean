import Protocol
import Orthogonal
import Compression

/-! The comparison witness in Euclidean coordinates, for arbitrary
finite sample spaces on both sides. Only short marginals enter. -/
namespace SharpSpan.Dyadic
open Finset Matrix
noncomputable section
open scoped Classical

variable {α I J : Type} [DecidableEq α]
variable {p : I → ℝ} {q : J → ℝ} {X : α → I → Bool} {Y : α → J → Bool} {t : ℕ}

def eta (b : Bool) : ℝ := if b then 1 else -1/15
def chi (b : Bool) : ℝ := if b then 1 else -1

def panel (p : I → ℝ) (X : α → I → Bool) (z : Bool → ℝ) (F : Finset (Finset α)) :
    Matrix I (↥F) ℝ :=
  Matrix.of fun x s => √(p x) * mono X z s.val x

def kernel (p : I → ℝ) (X : α → I → Bool) (q : J → ℝ) (Y : α → J → Bool)
    (F : Finset (Finset α)) := panel p X eta F * (panel q Y chi F)ᵀ

variable [Fintype I] [Fintype J]

private theorem panel_gram (hp : ∀ i, 0 ≤ p i) {r : ℝ}
    (law : LocalProduct p X r (2*t)) (z : Bool → ℝ)
    (center : (1-r)*z false + r*z true = 0)
    (F : Finset (Finset α)) (small : ∀ s ∈ F, s.card ≤ t) :
    (panel p X z F)ᵀ * panel p X z F =
      diagonal (fun s : ↥F => ((1-r)*(z false)^2 + r*(z true)^2)^s.val.card) := by
  ext s u
  have size := Nat.add_le_add (small _ s.property) (small _ u.property)
  rw [Matrix.mul_apply,diagonal_apply]
  have h := local_gram p X r (2*t) law z center s.val u.val (by omega)
  simp only [← Subtype.ext_iff] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  simp only [transpose_apply,panel,of_apply]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (hp i)]

theorem left_gram (hp : ∀ i, 0 ≤ p i) (law : LocalProduct p X (1/16) (2*t))
    (F : Finset (Finset α)) (small : ∀ s ∈ F, s.card ≤ t) :
    (panel p X eta F)ᵀ * panel p X eta F =
      diagonal (fun s : ↥F => (1/15:ℝ)^s.val.card) := by
  rw [panel_gram hp law eta (by norm_num [eta]) F small]
  norm_num [eta]

theorem right_gram (hq : ∀ j, 0 ≤ q j) (law : LocalProduct q Y (1/2) (2*t))
    (F : Finset (Finset α)) (small : ∀ s ∈ F, s.card ≤ t) :
    (panel q Y chi F)ᵀ * panel q Y chi F = 1 := by
  rw [panel_gram hq law chi (by norm_num [chi]) F small]
  ext i j
  norm_num [chi,diagonal_apply,Matrix.one_apply]

omit [Fintype I] in
theorem kernel_mul (hq : ∀ j, 0 ≤ q j) (law : LocalProduct q Y (1/2) (2*t))
    (F : Finset (Finset α)) (small : ∀ s ∈ F, s.card ≤ t) (empty : ∅ ∈ F) (i : I) :
    (∑ j, kernel p X q Y F i j * √(q j)) = √(p i) := by
  let e : ↥F := ⟨∅,empty⟩
  have right (j : J) : panel q Y chi F j e = √(q j) := by
    simp [e,panel,mono]
  have col (s : ↥F) :
      ∑ j, panel q Y chi F j s * √(q j) = if s = e then 1 else 0 := by
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,right] using
      congrArg (fun M : Matrix (↥F) (↥F) ℝ => M s e) (right_gram hq law F small)
  simp only [kernel,Matrix.mul_apply,transpose_apply,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,col]
  simp [panel,e,mono]

omit [DecidableEq α] [Fintype I] [Fintype J] in
theorem kernel_entry (p : I → ℝ) (X : α → I → Bool) (q : J → ℝ) (Y : α → J → Bool)
    (F : Finset (Finset α)) (i : I) (j : J) :
    kernel p X q Y F i j = √(p i) * √(q j) *
      ∑ s ∈ F, ∏ k ∈ s, eta (X k i) * chi (Y k j) := by
  rw [kernel,Matrix.mul_apply,mul_sum]
  conv_rhs => rw [← sum_attach]
  apply sum_congr rfl
  intro s _
  simp only [transpose_apply,panel,of_apply,mono,prod_mul_distrib]
  ring

variable [Fintype α]

def low (α : Type) [Fintype α] [DecidableEq α] (t : ℕ) :=
  ((univ : Finset α).powerset.filter fun s => s.card ≤ t)

def high (k : α) (t : ℕ) :=
  (((univ : Finset α).erase k).powerset.filter fun s => s.card = t)

omit [Fintype I] [Fintype J] in
theorem bit_eq (p : I → ℝ) (X : α → I → Bool) (q : J → ℝ) (Y : α → J → Bool)
    (k : α) (t : ℕ) :
    cut (down X Y k) (kernel p X q Y (low α t)) =
      cut (down X Y k) (kernel p X q Y (high k t)) := by
  ext i j
  by_cases h : down X Y k i j
  · have eq := directed_level (univ.erase k) (fun l => eta (X l i) * chi (Y l j))
      t k (notMem_erase _ _) (by simp [eta,chi,h.1,h.2])
    rw [insert_erase (mem_univ k)] at eq
    simp only [cut,of_apply,if_pos h,kernel_entry,low,high,sum_filter,eq]
  · simp [cut,h]

end
end SharpSpan.Dyadic
