import WDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Selection without any independence requirement on the selector. -/
namespace Witness
open Finset
variable {X I : Type} [Fintype X] [Fintype I] {L k h : ℕ}

theorem select_sum {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (F : I → X → ℝ) (hf : ∀ i x, 0 ≤ F i x) {u : ℝ} (hu : ∀ i, (∑ x, w x * F i x) ≤ u)
    (sel : X → I) :
    (∑ x, w x * F (sel x) x) ≤ (Fintype.card I : ℝ) * u := by
  calc
    _ ≤ ∑ x, ∑ i, w x * F i x := by
      exact sum_le_sum fun x _ => single_le_sum
        (f := fun i => w x * F i x) (fun i _ => mul_nonneg (hw x) (hf i x)) (mem_univ (sel x))
    _ ≤ ∑ _i : I, u := by rw [sum_comm]; exact sum_le_sum fun i _ => hu i
    _ = _ := by simp

theorem select_moment {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (F : I → X → ℝ) (hf : ∀ i x, 0 ≤ F i x) {u : ℝ} (hu : ∀ i, (∑ x, w x * (F i x)^h) ≤ u)
    (hh : 1 ≤ h) {v : ℝ} (hv : 0 ≤ v) (hc : (Fintype.card I : ℝ) * u ≤ v^h)
    (hj : ∀ t : X → ℝ, (∀ x, 0 ≤ t x) → (∑ x, w x * t x)^h ≤ ∑ x, w x * (t x)^h)
    (sel : X → I) :
    (∑ x, w x * F (sel x) x) ≤ v := by
  apply le_of_pow_le_pow_left₀ (by omega : h ≠ 0) hv
  exact (hj _ (fun x => hf (sel x) x)).trans
    ((select_sum hw (fun i x => (F i x)^h) (fun i x => pow_nonneg (hf i x) h) hu sel).trans hc)

theorem decay (k : ℕ) : Real.exp (-8 * (k:ℝ)) ≤ (1/512 : ℝ)^k := by
  have he : (512:ℝ) ≤ Real.exp 8 := by
    calc
      _ ≤ (1/2 + 1:ℝ)^16 := by norm_num
      _ ≤ (Real.exp (1/2))^16 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [mul_comm, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

theorem pay_children {N : ℝ} (hn : N ≤ Real.exp (2 * L)) (hl : L ≤ k) :
    N * Real.exp (-10 * (k:ℝ)) ≤ (1/512:ℝ)^k := by
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans (le_trans ?_ (decay k))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [show (L:ℝ) ≤ k by exact_mod_cast hl]

theorem pay_moment {N : ℝ} (hn : N ≤ Real.exp (2 * L)) (hh : 1 ≤ h) (hl : L ≤ k*h) :
    N * (3 * 4^h * Real.exp (-10 * (k:ℝ))^h) ≤ (12 * (1/512:ℝ)^k)^h := by
  have hc : N * Real.exp (-10 * (k:ℝ))^h ≤ ((1/512:ℝ)^k)^h := by
    rw [← pow_mul, ← Real.exp_nat_mul, show (h:ℝ)*(-10*k) = -10 * ((k*h:ℕ):ℝ) by push_cast; ring]
    exact pay_children hn hl
  calc
    _ = 3 * 4^h * (N * Real.exp (-10 * (k:ℝ))^h) := by ring
    _ ≤ (3^h * 4^h) * ((1/512:ℝ)^k)^h := by
      have h3 : (3:ℝ) ≤ 3^h := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hh
      exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity))
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

end Witness
