import Kernel
import LeafCount

/-!
Comparison theorem. The protocol is a condition on the support of the
two laws. Its correctness is independent of the signed witness.
-/
namespace SharpSpan.Dyadic
open Finset Matrix
noncomputable section
open scoped Classical

variable {α I J : Type} [DecidableEq α] [Fintype I] [Fintype J]
variable {p : I → ℝ} {q : J → ℝ} {X : α → I → Bool} {Y : α → J → Bool} {t d : ℕ}

def prob (p : I → ℝ) (P : I → Prop) := ∑ x, if P x then p x else 0
def root (p : I → ℝ) (P : I → Prop) (i : I) := if P i then √(p i) else 0

private theorem root_total (hp : ∀ i, 0 ≤ p i) (P : I → Prop) :
    (∑ i, root p P i ^ 2) = prob p P := by
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [root,h,Real.sq_sqrt (hp i)]

omit [DecidableEq α] in
private theorem normalized (hp : ∀ i, 0 ≤ p i)
    {r : ℝ} (law : LocalProduct p X r (2*t)) :
    ∑ i, (√(p i)) ^ 2 ≤ 1 := by
  simpa [Real.sq_sqrt,hp] using (law ∅ (by simp) (fun _ _ => 1)).le

variable [Fintype α]

private theorem split_estimate (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (lp : LocalProduct p X (1/16) (2*t)) (lq : LocalProduct q Y (1/2) (2*t))
    (P : I → Prop) (Q : J → Prop) :
    prob p P ≤ sn 3 (cut (fun i j => P i ∧ ¬ Q j) (kernel p X q Y (low α t))) +
      (prob p P + prob q Q)/2 := by
  let F := low α t
  let K := kernel p X q Y F
  let A := cut (fun i j => P i ∧ ¬ Q j) K
  have sm : ∀ s ∈ F, s.card ≤ t := fun _ h => (mem_filter.mp h).2
  have right := orthogonal_pair _ _ _ (left_gram hp lp F sm) (right_gram hq lq F sm)
    (fun s => pow_le_one₀ (by norm_num) (by norm_num)) (root p P) (root q Q)
  rw [root_total hp,root_total hq] at right
  have left := bilinear 3 A (fun i => √(p i)) (fun j => √(q j))
    (normalized hp lp) (normalized hq lq)
  refine le_trans ?_ (add_le_add left right)
  change _ ≤ _ + ∑ i, ∑ j, root p P i * K i j * root q Q j
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  have eq : (if P i then p i else 0) = ∑ j, root p P i * K i j * √(q j) := by
    simp only [mul_assoc, ← mul_sum]
    rw [show (∑ j, K i j * √(q j)) = √(p i) from
      kernel_mul hq lq F sm (by simp [F,low]) i]
    by_cases h : P i <;> simp [root,h,Real.mul_self_sqrt (hp i)]
  rw [eq]
  apply sum_congr rfl
  intro j _
  by_cases hi : P i <;> by_cases hj : Q j <;> simp [root,A,cut,hi,hj]

private theorem bit_bound (hm : Fintype.card α = 4096*t)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (lp : LocalProduct p X (1/16) (2*t)) (lq : LocalProduct q Y (1/2) (2*t))
    (P : I → Prop) (Q : J → Prop) (k : α) :
    sn 3 (cut (down X Y k) (cut (fun i j => P i ∧ ¬ Q j)
      (kernel p X q Y (low α t)))) ≤ (1/2:ℝ)^t := by
  rw [cuts_comm,bit_eq]
  apply (rectangle 3 _ P (fun j => ¬ Q j)).trans
  apply (rectangle 3 _ (fun i => X k i = true) (fun j => Y k j = false)).trans
  apply (pow_le_pow_iff_left₀ (nn _ _) (by positivity) (by decide : (16:ℕ) ≠ 0)).mp
  have eq : ∀ s ∈ high k t, s.card = t := fun _ h => (mem_filter.mp h).2
  have sm : ∀ s ∈ high k t, s.card ≤ t := fun s h => (eq s h).le
  rw [kernel,diagonal_cost _ _ _ (left_gram hp lp _ sm) (right_gram hq lq _ sm)]
  exact leaf_count hm _ eq

/-- Only the 2t-coordinate marginals of each distribution are required.
The two tests can be different, on arbitrary finite label spaces. -/
theorem formula_gap (hm : Fintype.card α = 4096*t)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (lp : LocalProduct p X (1/16) (2*t)) (lq : LocalProduct q Y (1/2) (2*t))
    (P : I → Prop) (Q : J → Prop)
    (tree : Protocol X Y d (fun i j => 0 < p i ∧ 0 < q j ∧ P i ∧ ¬ Q j)) :
    prob p P - prob q Q ≤ 2 * 16^d * (1/2:ℝ)^t := by
  refine protocol_gap tree _ ?_ _ _ (split_estimate hp hq lp lq P Q)
    (bit_bound hm hp hq lp lq P Q)
  intro i j h
  by_cases a : 0 < p i
  · by_cases b : 0 < q j
    · refine ⟨a,b,?_⟩
      by_contra no
      simp [cut,no] at h
    · simp [cut,kernel_entry,le_antisymm (not_lt.mp b) (hq j)] at h
  · simp [cut,kernel_entry,le_antisymm (not_lt.mp a) (hp i)] at h

#print axioms formula_gap

end
end SharpSpan.Dyadic
