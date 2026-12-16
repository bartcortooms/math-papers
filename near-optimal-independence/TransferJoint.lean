import TransferForm
import TransferLaw
import Mathlib.Tactic.Linarith

/-! Products of shifts can be tested at the same positive depth.
Matching identifies the mean of the truncated product with the uniform
mean of the original product. Only the approximation under P is needed. -/
namespace CircuitTransfer
open Finset Witness

variable {ι : Type}

private theorem product_form {d n s : ℕ} {f : Fn ι} (hd : 1 ≤ d)
    (hf : Form d n f) (v : Fin s → Bits ι) (S : Finset (Fin s)) :
    Form d (S.card*n) (fun x => ∏ i ∈ S, f (shift x (v i))) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Form.one (ι := ι) d)
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi, Nat.succ_mul, prod_insert hi]
    rw [Nat.add_comm (S.card*n) n]
    exact (hf.shifted (v i)).append ih hd

private theorem product_size {n s L : ℕ} (hl : 1 ≤ L) (hs : s ≤ 2*L)
    (hn : (n : ℝ) ≤ Real.exp L) : ((s*n : ℕ) : ℝ) ≤ Real.exp (2*L) := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have small : (s:ℝ) ≤ Real.exp L := by
    calc
      _ ≤ 2*(L:ℝ) := by exact_mod_cast hs
      _ ≤ ((L:ℝ)/2 + 1)^2 := by linarith only [sq_nonneg ((L:ℝ)/2 - 1)]
      _ ≤ Real.exp ((L:ℝ)/2)^2 :=
        pow_le_pow_left₀ (by linarith only [hl']) (Real.add_one_le_exp _) _
      _ = Real.exp L := by rw [sq, ← Real.exp_add, add_halves]
  rw [Nat.cast_mul, two_mul, Real.exp_add]
  exact mul_le_mul small hn (Nat.cast_nonneg _) (Real.exp_pos _).le

variable [Fintype ι] [DecidableEq ι]

private theorem trunc_mean {W : ℕ} {P : Fn ι} (hm : Match P (2*W)) (g : Fn ι) :
    (∑ x, P x * ReviewBridge.trunc W g x) = ∑ x, fair ι * g x := by
  let c (U : Finset ι) := if U.card ≤ W then hat g U else 0
  calc
    _ = ∑ U, c U * ∑ x, P x * chi U x := by
      simp only [ReviewBridge.trunc, ReviewMask.walsh, c, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_eq_single_of_mem ∅ (mem_univ _)]
      · rw [moment hm ∅ (by simp)]
        simp [c, hat, chi]
      · intro U _ hu
        by_cases small : U.card ≤ W
        · rw [moment hm U (by omega), if_neg hu, mul_zero]
        · simp [c, small]

/-- The approximation hypothesis applies to formulas of the same depth
and enlarged size, even if some shifts are repeated. -/
theorem form_joint {d n L W : ℕ} {P f : Fn ι} (hd : 1 ≤ d) (hl : 1 ≤ L)
    (hf : Form d n f) (hn : (n:ℝ) ≤ Real.exp L) (hm : Match P (2*W))
    (hP : ∀ x, 0 ≤ P x) (total : ∑ x, P x = 1)
    (approx : ∀ {m : ℕ} {g : Fn ι}, Form d m g → (m:ℝ) ≤ Real.exp (2*L) →
      (∑ x, P x * (ReviewBridge.trunc W g x - g x)^2) ≤ Real.exp (-200*(L:ℝ))^2) :
    Joint P f L := by
  intro s _ hs v
  let g : Fn ι := fun x => ∏ i, f (shift x (v i))
  have form : Form d (s*n) g := by
    simpa only [card_univ, Fintype.card_fin] using product_form hd hf v univ
  have error := approx form (product_size hl hs hn)
  let e (x : Bits ι) := ReviewBridge.trunc W g x - g x
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r := fun x => P x * e x) (f := P) (g := fun x => P x * (e x)^2)
    (fun x _ => hP x) (fun x _ => mul_nonneg (hP x) (sq_nonneg _))
    (fun _ _ => by ring)
  rw [total, one_mul] at cs
  change |(∑ x, P x * g x) - ∑ x, fair ι * g x| ≤ _
  rw [← trunc_mean hm g, abs_sub_comm, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq_abs]
  exact cs.trans error

#print axioms form_joint

end CircuitTransfer
