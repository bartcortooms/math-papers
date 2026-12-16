import WMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional thinning of a depth-d decision tree. A frozen query
follows the given input. For a surviving query charge the two children
at one less depth. The erased coordinate is independent of that charge. -/
namespace Witness
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Fn ι} {x : Bits ι} {R : Finset ι}

omit [Fintype ι] in
private theorem bad_nonneg' (f : Fn ι) (k : ℕ) (x : Bits ι) (R : Finset ι) :
    0 ≤ bad f k x R := by
  unfold bad
  split <;> norm_num

private def charge (f : Fn ι) (x : Bits ι) (R : Finset ι) : ℕ → ℝ
  | 0 => 1
  | k+1 => bad f k x R

omit [Fintype ι] in
private theorem thin_query {i : ι} (hi : i ∈ R) (f : Fn ι) (x : Bits ι)
    (T : Finset ι) (k : ℕ) :
    bad f k x (R ∩ T) ≤ bad f k (setBit x i (x i)) (R.erase i ∩ T) +
      (if i ∈ T then
        charge f (setBit x i false) (R.erase i ∩ T) k +
        charge f (setBit x i true) (R.erase i ∩ T) k else 0) := by
  by_cases hit : i ∈ T
  · rw [if_pos hit]
    refine le_trans ?_ (le_add_of_nonneg_left (bad_nonneg' _ _ _ _))
    cases k with
    | zero => simp only [charge,bad]; split <;> norm_num
    | succ k =>
      have build (ch : ∀ v, Easy f (setBit x i v) (R.erase i ∩ T) k) :
          Easy f x (R ∩ T) (k+1) := by
        apply Easy.query i (mem_inter.mpr ⟨hi,hit⟩)
        have eq : (R ∩ T).erase i = R.erase i ∩ T := by
          ext j
          simp only [mem_erase,mem_inter,and_assoc]
        rw [eq]
        exact ch
      simp only [charge,bad]
      split
      · split <;> split <;> norm_num
      · rename_i no
        split
        · rename_i first
          split
          · rename_i second
            exact (no (build (fun v => by cases v; exact first; exact second))).elim
          · norm_num
        · split <;> norm_num
  · have eq : R.erase i ∩ T = R ∩ T := by
      ext j
      by_cases h : j = i <;> simp [h,hit]
    simp [hit,eq,setBit]

theorem thin_easy {d : ℕ} (ht : Easy f x R d) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ T : Finset ι, mask q T * bad f k x (R ∩ T)) ≤
      (d.choose (k+1) : ℝ) * (2*q)^(k+1) := by
  induction ht generalizing k with
  | @leaf x R d h =>
    have ok (T : Finset ι) : Easy f x (R ∩ T) k := by
      apply Easy.leaf
      exact fun y hy => h y fun j hj => hy j fun hj' => hj (mem_inter.mp hj').1
    simp only [bad,ok,if_true,mul_zero,sum_const_zero]
    positivity
  | @query x R d i hi _ ih =>
    let g (v : Bool) (T : Finset ι) := charge f (setBit x i v) (R.erase i ∩ T) k
    let pay (T : Finset ι) := g false T + g true T
    have independent (T : Finset ι) : pay (T.erase i) = pay T := by
      have eq : R.erase i ∩ T.erase i = R.erase i ∩ T := by
        ext j
        by_cases h : j = i <;> simp [h]
      simp only [pay,g,eq]
    have cost (v : Bool) : (∑ T, mask q T * g v T) ≤
        (d.choose k : ℝ) * (2*q)^k := by
      unfold g
      cases k with
      | zero => simp [charge,mask_total]
      | succ k => exact ih v k
    refine le_trans (sum_le_sum (s := (univ : Finset (Finset ι)))
      fun T _ => mul_le_mul_of_nonneg_left (thin_query hi f x T k) (mask_nn hq hu T)) ?_
    simp only [mul_add,sum_add_distrib]
    rw [mask_coord q i pay independent]
    unfold pay
    simp only [mul_add,sum_add_distrib]
    rw [← mul_add q]
    refine (add_le_add (ih (x i) k)
      (mul_le_mul_of_nonneg_left (add_le_add (cost false) (cost true)) hq)).trans_eq ?_
    rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
    ring

#print axioms thin_easy
end
end Witness
