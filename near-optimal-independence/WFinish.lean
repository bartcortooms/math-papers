import WDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average the pointwise estimate using a maximizing index at each input.
The same selector then works at all degrees in the two-regime moment bound. -/
namespace Witness
open Finset
noncomputable section

private theorem weighted_degree {k r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (h : x ≤ if k < r then 64 else 64 * (1/512:ℝ)^k) :
    (162:ℝ)^k * x ≤ 324^r * (1/2:ℝ)^k := by
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (162:ℝ)^k)).trans ?_
  split
  · rename_i hkr
    rw [show (162:ℝ) = 324 * (1/2) by norm_num, mul_pow, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ (324:ℝ)^(k+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hkr
  · rw [mul_left_comm _ (64:ℝ), ← mul_pow]
    have hc : (64:ℝ) ≤ 324^r :=
      (show (64:ℝ) ≤ 324^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hr)
    exact mul_le_mul hc (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      (by positivity) (by positivity)

private theorem half_geometric (n : ℕ) : (∑ k ∈ range n, (1/2:ℝ)^k) ≤ 2 := by
  have eq : (∑ k ∈ range n, (1/2:ℝ)^k) = 2 - 2 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [eq]
  exact sub_le_self _ (by positivity)

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I] {W : ℕ}

theorem finish_energy (G : Grid W) (a b : ℕ) (hr : 1 ≤ a+b) {δ : ℝ} (hd : 0 ≤ δ)
    (P : Fn ι) (hP : ∀ x, 0 ≤ P x) (g : I → Fn ι)
    (hp : ∀ i x, δ^(a+2*b) * energy (g i) a b x ≤
      2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * B G k δ (g i) x)
    (hm : ∀ k, k ≤ W → ∀ sel : Bits ι → I,
      (∑ x, P x * B G k δ (g (sel x)) x) ≤
        if k < a+b then 64 else 64 * (1/512:ℝ)^k) :
    δ^(a+2*b) * (∑ x, P x * univ.sup' univ_nonempty (fun i => energy (g i) a b x)) ≤
      (20736:ℝ)^(a+2*b) := by
  classical
  have best (x : Bits ι) : ∃ i : I,
      univ.sup' univ_nonempty (fun j => energy (g j) a b x) = energy (g i) a b x := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j => energy (g j) a b x)
    exact ⟨i, hi⟩
  obtain ⟨sel, hsel⟩ := Classical.axiomOfChoice best
  let F (k : ℕ) (x : Bits ι) := B G k δ (g (sel x)) x
  calc
    _ ≤ δ^(a+2*b) * ∑ x, P x * energy (g (sel x)) a b x := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _)
      simp_rw [hsel]
      exact le_rfl
    _ ≤ ∑ x, 2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * (P x * F k x) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro x _
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (hp (sel x) x) (hP x)).trans_eq ?_
      simp only [F, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = 2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * ∑ x, P x * F k x := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ 2 * 16^a * ∑ k ∈ range (W+1), (324:ℝ)^(a+b) * (1/2:ℝ)^k := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro k hk
      exact weighted_degree hr (hm k (Nat.le_of_lt_succ (mem_range.mp hk)) sel)
    _ ≤ 2 * 16^a * ((324:ℝ)^(a+b) * 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (half_geometric _) (by positivity)) (by positivity)
    _ = 4 * 16^a * (324:ℝ)^(a+b) := by ring
    _ ≤ (4:ℝ)^(a+2*b) * 16^(a+2*b) * 324^(a+2*b) := by
      have h4 : (4:ℝ) ≤ 4^(a+2*b) :=
        (pow_one (4:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact mul_le_mul (mul_le_mul h4 (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by positivity)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

#print axioms finish_energy

end
end Witness
