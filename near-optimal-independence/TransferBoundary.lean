import ReviewBridge
import WGram
import Mathlib.Tactic.Linarith

/-!
The commutator with a literal is supported by the unpaired terms of the
truncation kernel. Only the degree-W terms omitting the literal's bit
are needed for the pointwise identity.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewMask ReviewBridge
variable {ι : Type}

def literal (i : ι) (v : Bool) : Fn ι := fun x => if x i = v then 1 else 0

variable [Fintype ι] [DecidableEq ι]

def boundary (W : ℕ) (i : ι) (h : Fn ι) : Fn ι :=
  walsh (fun S => if S.card = W ∧ i ∉ S then hat h S else 0)

private theorem pair_supports (W : ℕ) (i : ι) (d : Finset ι → ℝ)
    (hd : ∀ S, i ∉ S → d (insert i S) = -d S) :
    (∑ S : Finset ι, if S.card ≤ W then d S else 0) =
      ∑ S : Finset ι, if S.card = W ∧ i ∉ S then d S else 0 := by
  let F (S : Finset ι) := (if S.card ≤ W then d S else 0) -
    (if S.card = W ∧ i ∉ S then d S else 0)
  have pair (S : Finset ι) (hi : i ∉ S) : F (insert i S) = -F S := by
    rcases lt_trichotomy S.card W with h | h | h
    · simp [F, card_insert_of_notMem hi, hd S hi, h.le, h.ne, Nat.succ_le_of_lt h]
    · simp [F, card_insert_of_notMem hi, hi, h]
    · simp [F, card_insert_of_notMem hi, not_le.mpr h, h.ne',
        show ¬ S.card + 1 ≤ W by omega]
  let flip (S : Finset ι) := if i ∈ S then S.erase i else insert i S
  have inv (S : Finset ι) : flip (flip S) = S := by
    by_cases hi : i ∈ S
    · simp [flip, hi, insert_erase hi]
    · simp [flip, hi, erase_insert hi]
  have swap (S : Finset ι) : F (flip S) = -F S := by
    by_cases hi : i ∈ S
    · have eq := pair (S.erase i) (notMem_erase i S)
      rw [insert_erase hi] at eq
      simp [flip, hi, eq]
    · simp [flip, hi, pair S hi]
  let e : Finset ι ≃ Finset ι := ⟨flip, flip, inv, inv⟩
  have eq : (∑ S, F (flip S)) = ∑ S, F S := Equiv.sum_comp e F
  simp_rw [swap, sum_neg_distrib] at eq
  rw [← sub_eq_zero, ← sum_sub_distrib]
  change (∑ S, F S) = 0
  linarith only [eq]

private def contribution (i : ι) (v : Bool) (h : Fn ι) (x : Bits ι) (S : Finset ι) : ℝ :=
  literal i v x * (hat h S * chi S x) - hat (fun y => literal i v y * h y) S * chi S x

private theorem cancel_pair (i : ι) (v : Bool) (h : Fn ι) (x : Bits ι)
    (S : Finset ι) (hi : i ∉ S) :
    contribution i v h x (insert i S) = -contribution i v h x S := by
  simp only [contribution, hat, chi, prod_insert hi, sum_mul, mul_sum, ← sum_sub_distrib,
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  cases hx : x i <;> cases hy : y i <;> cases v <;>
    simp [literal, sign, hx, hy]

private theorem masked_sum (i : ι) (v : Bool) (h : Fn ι) (x : Bits ι)
    (p : Finset ι → Prop) [DecidablePred p] :
    literal i v x * walsh (fun S => if p S then hat h S else 0) x -
        walsh (fun S => if p S then hat (fun y => literal i v y * h y) S else 0) x =
      ∑ S, if p S then contribution i v h x S else 0 := by
  unfold walsh
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hs : p S <;> simp [hs, contribution]

/-- Exact cancellation holds pointwise, before any choice of input law. -/
theorem literal_commutator (W : ℕ) (i : ι) (v : Bool) (h : Fn ι) (x : Bits ι) :
    literal i v x * trunc W h x - trunc W (fun y => literal i v y * h y) x =
      literal i v x * boundary W i h x - boundary W i (fun y => literal i v y * h y) x := by
  unfold trunc boundary
  rw [masked_sum i v h x (fun S => S.card ≤ W),
      masked_sum i v h x (fun S => S.card = W ∧ i ∉ S)]
  exact pair_supports W i _ (cancel_pair i v h x)

variable {W : ℕ} {P : Fn ι}

private theorem boundary_norm (hm : Match P (2*W)) (i : ι) (h : Fn ι) :
    (∑ x, P x * (boundary W i h x)^2) ≤
      ∑ S : Finset ι, if S.card = W then (hat h S)^2 else 0 := by
  let c (S : Finset ι) := if S.card = W ∧ i ∉ S then hat h S else 0
  have support (S : Finset ι) (hs : W < S.card) : c S = 0 := by simp [c, hs.ne']
  apply (gram hm c support).trans_le
  apply sum_le_sum
  intro S _
  by_cases hS : S.card = W <;> by_cases hi : i ∈ S <;> simp [c, hS, hi, sq_nonneg]

/-- Matching through 2W suffices, even though multiplication by a
literal can raise the degree to W+1. -/
theorem literal_boundary (hm : Match P (2*W)) (hP : ∀ x, 0 ≤ P x)
    (i : ι) (v : Bool) (h : Fn ι) :
    (∑ x, P x * (literal i v x * trunc W h x - trunc W (fun y => literal i v y * h y) x)^2)
      ≤ 2 * (∑ S : Finset ι, if S.card = W then (hat h S)^2 else 0) +
        2 * (∑ S : Finset ι, if S.card = W then (hat (fun y => literal i v y * h y) S)^2 else 0) := by
  let g : Fn ι := fun y => literal i v y * h y
  calc
    _ ≤ 2 * (∑ x, P x * (boundary W i h x)^2) +
        2 * (∑ x, P x * (boundary W i g x)^2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [literal_commutator, mul_left_comm (2:ℝ) (P x), mul_left_comm (2:ℝ) (P x),
        ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hP x)
      change (literal i v x * boundary W i h x - boundary W i g x)^2 ≤ _
      by_cases hx : x i = v
      · rw [literal, if_pos hx, one_mul]
        linarith only [sq_nonneg (boundary W i h x + boundary W i g x)]
      · rw [literal, if_neg hx, zero_mul]
        linarith only [sq_nonneg (boundary W i h x), sq_nonneg (boundary W i g x)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (boundary_norm hm i h) (by norm_num))
        (mul_le_mul_of_nonneg_left (boundary_norm hm i g) (by norm_num))

#print axioms literal_commutator
#print axioms literal_boundary

end
end CircuitTransfer
