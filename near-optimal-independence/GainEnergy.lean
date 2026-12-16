import GainDefs
import WFinish
import WMain

/-! Spectral energy with a retained exponential gain. At high degrees we
use one copy of the small-error estimate and fifteen of the geometric
estimate, since 324^16 ≤ 512^15. -/
namespace CircuitTransfer
open Finset Witness

private theorem high_degree_gain {k : ℕ} {x E : ℝ} (hE : 0 ≤ E)
    (hs : x ≤ E^16) (hm : x ≤ 64 * (1/512:ℝ)^k) :
    x ≤ E * (64 * (1/324:ℝ)^k) := by
  by_cases hx : x ≤ 0
  · exact hx.trans (by positivity)
  have hn := le_of_not_ge hx
  have ratio : (1/512:ℝ)^15 ≤ (1/324:ℝ)^16 := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  calc
    _ = x * x^15 := by ring
    _ ≤ E^16 * (64 * (1/512:ℝ)^k)^15 :=
      mul_le_mul hs (pow_le_pow_left₀ hn hm 15) (by positivity) (by positivity)
    _ = E^16 * (64^15 * ((1/512:ℝ)^15)^k) := by
      rw [mul_pow (64:ℝ), pow_right_comm _ k 15]
    _ ≤ E^16 * (64^16 * ((1/324:ℝ)^16)^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num)
        (pow_le_pow_left₀ (by positivity) ratio k) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [pow_right_comm _ 16 k, ← mul_pow, ← mul_pow]

private theorem weighted_gain {l k r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) {x : ℝ}
    (hs : x ≤ Real.exp (-160*(l:ℝ)))
    (hm : x ≤ if k < r then 64 else 64 * (1/512:ℝ)^k) :
    (162:ℝ)^k * x ≤ Real.exp (-10*(l:ℝ)) * 324^r * (1/2:ℝ)^k := by
  by_cases hkr : k < r
  · have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
    have hu := hs.trans (show Real.exp (-160*(l:ℝ)) ≤ Real.exp (-10*(l:ℝ)) by
      rw [Real.exp_le_exp]; linarith only [hl'])
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (162:ℝ)^k)).trans ?_
    rw [show (162:ℝ) = 324 * (1/2) by norm_num, mul_pow, mul_comm _ (Real.exp _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkr.le) (by positivity))
      (by positivity)
  · rw [if_neg hkr] at hm
    have e : Real.exp (-160*(l:ℝ)) = Real.exp (-10*(l:ℝ))^16 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e] at hs
    have hu := high_degree_gain (Real.exp_pos _).le hs hm
    have hc : (64:ℝ) ≤ 324^r :=
      (show (64:ℝ) ≤ 324^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hr)
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (162:ℝ)^k)).trans ?_
    rw [mul_left_comm _ (Real.exp _), mul_left_comm _ (64:ℝ), ← mul_pow,
      show (162:ℝ) * (1/324) = 1/2 by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
      (by positivity)

private theorem half_sum (n : ℕ) : (∑ k ∈ range n, (1/2:ℝ)^k) ≤ 2 := by
  have eq : (∑ k ∈ range n, (1/2:ℝ)^k) = 2 - 2 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [eq]
  exact sub_le_self _ (by positivity)

private theorem absorb_gain {a b : ℕ} (hr : 1 ≤ a+b) :
    (4:ℝ) * 16^a * 324^(a+b) ≤ 20736^(a+2*b) := by
  have h4 : (4:ℝ) ≤ 4^(a+2*b) :=
    (pow_one (4:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  calc
    _ ≤ (4:ℝ)^(a+2*b) * 16^(a+2*b) * 324^(a+2*b) :=
      mul_le_mul (mul_le_mul h4 (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by positivity)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

theorem spec_energy {ι : Type} [Fintype ι] [DecidableEq ι] {W a b l j : ℕ}
    (hl : 1 ≤ l) (hr : 1 ≤ a+b) (G : Grid W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (g : Finset ι → Fn ι) (hg : ∀ S, low (g S) W)
    (hs : ∀ k, k ≤ W → (∑ S ∈ upperSets ι j, B G k δ (g S) (fun _ => true)) ≤
      Real.exp (-160*(l:ℝ)))
    (hm : ∀ k, k ≤ W → (∑ S ∈ upperSets ι j, B G k δ (g S) (fun _ => true)) ≤
      if k < a+b then 64 else 64 * (1/512:ℝ)^k) :
    δ^(a+2*b) * (∑ S ∈ upperSets ι j, energy (g S) a b (fun _ => true)) ≤
      Real.exp (-10*(l:ℝ)) * (20736:ℝ)^(a+2*b) := by
  let F (k : ℕ) (S : Finset ι) := B G k δ (g S) (fun _ => true)
  let E := Real.exp (-10*(l:ℝ))
  have pE : 0 < E := Real.exp_pos _
  calc
    _ ≤ ∑ S ∈ upperSets ι j, 2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * F k S := by
      rw [mul_sum]
      exact sum_le_sum fun S _ =>
        point_energy post_exists G a b hd hu (g S) (hg S) (fun _ => true)
          (fun k _ => aux_bound G k a hd hu (g S) (fun _ => true))
    _ = 2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * ∑ S ∈ upperSets ι j, F k S := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ 2 * 16^a * ∑ k ∈ range (W+1), E * 324^(a+b) * (1/2:ℝ)^k := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro k hk
      have hw := Nat.le_of_lt_succ (mem_range.mp hk)
      exact weighted_gain hl hr (hs k hw) (hm k hw)
    _ ≤ 2 * 16^a * (E * 324^(a+b) * 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (half_sum _) (by positivity)) (by positivity)
    _ = E * (4 * 16^a * 324^(a+b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_gain hr) pE.le

#print axioms spec_energy

end CircuitTransfer
