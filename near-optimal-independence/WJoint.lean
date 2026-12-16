import WFourier
import WMask
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Transfer moments of B by pairing against a signed mass q. Each factor uses
two shifts, and only the two signed kernels contribute to the cost.
-/
namespace Witness
open Finset

private theorem joint_mix {X Y : Type} [Fintype X] [Fintype Y]
    (q : X → ℝ) (c : Y → ℝ) (g : Y → X → ℝ)
    {A M : ℝ} (hc : (∑ y, |c y|) ≤ A) (hm : 0 ≤ M)
    (h : ∀ y, |∑ x, q x * g y x| ≤ M) :
    |∑ x, q x * ∑ y, c y * g y x| ≤ A * M := by
  calc
    _ = |∑ y, c y * ∑ x, q x * g y x| := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [mul_left_comm]
    _ ≤ ∑ y, |c y * ∑ x, q x * g y x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |c y| * M := by
      apply sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc hm

private theorem joint_avg {X Y : Type} [Fintype X] [Fintype Y]
    (q : X → ℝ) (c : Y → ℝ) (g : Y → X → ℝ)
    (hc : ∀ y, 0 ≤ c y) (ht : (∑ y, c y) = 1)
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ y, |∑ x, q x * g y x| ≤ M) :
    |∑ x, q x * ∑ y, c y * g y x| ≤ M := by
  have ha : (∑ y, |c y|) ≤ 1 := by
    simp_rw [abs_of_nonneg (hc _)]
    exact ht.le
  simpa only [one_mul] using joint_mix q c g ha hm h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W L k : ℕ}

private theorem joint_pair (G : Grid W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hker : ∀ (R : Finset ι) (z : Bits ι), (∑ v, |ker G k R z v|) ≤ 2)
    (q f : Fn ι) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ v w, |∑ x, q x * f (shift x v) * f (shift x w)| ≤ M) :
    |∑ x, q x * B G k δ f x| ≤ 4 * M := by
  refine joint_avg q (mask δ) (fun R x => ∑ z, fair ι * (part G k f x R z)^2)
    (mask_nn hd hu) (mask_total ι δ) (by positivity) ?_
  intro R
  refine joint_avg q (fun _ : Bits ι => fair ι) (fun z x => (part G k f x R z)^2)
    (fun _ => fair_nn ι) (fair_total ι) (by positivity) ?_
  intro z
  let g := fun (v x : Bits ι) => f (shift x v)
  simp only [sq, ← mul_assoc]
  rw [show (4:ℝ) * M = 2 * (2 * M) by ring]
  refine joint_mix (fun x => q x * part G k f x R z) (ker G k R z) g
    (hker R z) (by positivity) ?_
  intro v
  have b := joint_mix (fun x => q x * g v x) (ker G k R z) g (hker R z) hm (h v)
  simpa only [part, g, mul_right_comm] using b

/-- Induct with the first two shifts absorbed in q. The empty product is
used only inside the induction, after all required shifts have been chosen. -/
private theorem joint_iter (G : Grid W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hker : ∀ (R : Finset ι) (z : Bits ι), (∑ v, |ker G k R z v|) ≤ 2)
    (q f : Fn ι) {ε : ℝ} (he : 0 ≤ ε) (h : ℕ)
    (test : ∀ v : Fin (2*h) → Bits ι, |∑ x, q x * ∏ j, f (shift x (v j))| ≤ ε) :
    |∑ x, q x * (B G k δ f x)^h| ≤ 4^h * ε := by
  induction h generalizing q with
  | zero => simpa using test (fun _ => fun _ => true)
  | succ h ih =>
    calc
      _ = |∑ x, (q x * (B G k δ f x)^h) * B G k δ f x| := by
        simp only [pow_succ, mul_assoc]
      _ ≤ 4 * (4^h * ε) := by
        refine joint_pair G hd hu hker (fun x => q x * (B G k δ f x)^h) f
          (by positivity) ?_
        intro v w
        have b := ih (fun x => q x * f (shift x v) * f (shift x w)) (by
          intro u
          let u' : Fin (2*h+1) → Bits ι := Fin.cons w u
          let u'' : Fin (2*h+1+1) → Bits ι := Fin.cons v u'
          rw [show 2*(h+1) = 2*h+1+1 by omega] at test
          simpa only [u'', u', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            mul_assoc] using test u'')
        simpa only [mul_assoc, mul_comm, mul_left_comm] using b
      _ = _ := by rw [pow_succ', mul_assoc]

/-- The degree restriction is needed upstream to obtain the kernel norm bound.
The transfer itself uses only the norm and joint moment estimates. -/
theorem joint_power (G : Grid W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {P f : Fn ι}
    (hj : Joint P f L) (_hk : k ≤ W) (hker : ∀ (R : Finset ι) (z : Bits ι), (∑ v, |ker G k R z v|) ≤ 2)
    {h : ℕ} (h1 : 1 ≤ h) (hl : h ≤ L) :
    (∑ x, P x * (B G k δ f x)^h) ≤ (∑ x, fair ι * (B G k δ f x)^h) +
      4^h * Real.exp (-200 * (L:ℝ)) := by
  have b := joint_iter G hd hu hker (fun x => P x - fair ι) f
    (Real.exp_pos (-200 * (L:ℝ))).le h (by
      intro v
      simpa only [sub_mul, sum_sub_distrib] using hj (2*h) (by omega) (by omega) v)
  simp only [sub_mul, sum_sub_distrib] at b
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans b)

#print axioms joint_power

end Witness
