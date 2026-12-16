import ExactTarget
import ChowAnti

/-! Fourth moments on the sign cube and the margin forced by a nearly constant label. -/
namespace Chow.Exact
noncomputable section
open Finset AntiProof

private lemma cube_step (x y b : ℝ) (h : x - y = 2 * b) :
    b * (x^3 - y^3) ≤ 3 * b^2 * (x * x + y * y) := by
  rw [show y = x - 2 * b by linarith]
  nlinarith only [sq_nonneg (b^2)]

theorem fourth : Fourth := by
  intro ι _ _ a
  have pair := pairing a (fun x => (lin a x)^3)
  have h (i : ι) :
      (∑ x, a i * bit (x i) * ((lin a x)^3 - (lin a (toggle i x))^3)) ≤
        (a i)^2 * (6 * ((Fintype.card (Cube ι) : ℝ) * energy a)) := by
    calc
      _ ≤ ∑ x, 3 * (a i)^2 *
          (lin a x * lin a x + lin a (toggle i x) * lin a (toggle i x)) := by
        refine sum_le_sum fun x _ => ?_
        have hsq : (a i * bit (x i))^2 = (a i)^2 := by
          cases hxi : x i <;> simp [bit, zi]
        simpa only [hsq] using cube_step _ _ _ (lin_toggle a i x)
      _ = _ := by
        have hinv := (toggle_bij i).sum_comp (fun x => lin a x * lin a x)
        rw [← mul_sum, sum_add_distrib, hinv, second]
        ring
  have hsum := sum_le_sum (s := univ) (fun i _ => h i)
  rw [pair, ← sum_mul] at hsum
  have hp (x : Cube ι) : lin a x * (lin a x)^3 = (lin a x)^4 := by ring
  simp only [hp] at hsum
  change 2 * _ ≤ energy a * _ at hsum
  rw [avg, div_le_iff₀ (by positivity)]
  linarith only [hsum]

variable {ι : Type}

private def opposite (x : Cube ι) : Cube ι := fun i => !(x i)

private lemma opposite_bij : Function.Bijective (opposite (ι := ι)) := by
  apply Function.Involutive.bijective
  intro x
  funext i
  simp [opposite]

variable [Fintype ι]

private lemma lin_opposite (v : ι → ℝ) (x : Cube ι) :
    lin v (opposite x) = -lin v x := by
  unfold lin
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [opposite, bit, zi, hx]

/- If every large value has one bad endpoint, the fourth moment must exceed
the bound. The square (W² - 4E)² gives the required pointwise estimate. -/
private theorem good_pair [DecidableEq ι] (four : Fourth) (v : ι → ℝ) (bad : Cube ι → Prop)
    (hv : 0 < energy v) (hp : prob bad ≤ 1 / 1024) :
    ∃ x, ¬bad x ∧ ¬bad (opposite x) ∧ energy v ≤ 4 * (lin v x)^2 := by
  classical
  by_contra hnone
  let m := fun x => if bad x then (1 : ℝ) else 0
  have hpt (x : Cube ι) :
      8 * energy v * (lin v x * lin v x) ≤ 2 * (energy v)^2 + (lin v x)^4 +
        16 * (energy v)^2 * (m x + m (opposite x)) := by
    by_cases h : bad x ∨ bad (opposite x)
    · have hcount : 1 ≤ m x + m (opposite x) := by
        unfold m
        rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
      have hbad := mul_le_mul_of_nonneg_left hcount (sq_nonneg (energy v))
      nlinarith only [sq_nonneg ((lin v x)^2 - 4 * energy v), sq_nonneg (energy v), hbad]
    · obtain ⟨hl, hr⟩ := not_or.mp h
      have hsmall : 4 * (lin v x)^2 ≤ energy v :=
        le_of_not_ge fun hge => hnone ⟨x, hl, hr, hge⟩
      have hb := mul_le_mul_of_nonneg_left hsmall hv.le
      simp only [m, if_neg hl, if_neg hr, add_zero, mul_zero]
      nlinarith only [hb, sq_nonneg ((lin v x)^2)]
  have hsum := sum_le_sum (s := univ) (fun x _ => hpt x)
  rw [← mul_sum, second, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, sum_add_distrib, opposite_bij.sum_comp m] at hsum
  have hn : (0 : ℝ) < Fintype.card (Cube ι) := by positivity
  have hf := (div_le_iff₀ hn).mp (four ι v)
  have hcost : (∑ x, m x) ≤ 1 / 1024 * (Fintype.card (Cube ι) : ℝ) :=
    (div_le_iff₀ hn).mp hp
  have hcost' := mul_le_mul_of_nonneg_left hcost (sq_nonneg (energy v))
  linarith only [hsum, hf, hcost', mul_pos hn (sq_pos_of_pos hv)]

private lemma correct_sign {s t : ℝ} (h : sgn t = s) : 0 ≤ s * t := by
  rw [← h, sgn]
  split <;> linarith

theorem margin : Fourth → Margin := by
  intro four ι _ _ v t s hv hs hp
  obtain ⟨x, hx, hy, hx2⟩ := good_pair four v (fun z => sgn (t + lin v z) ≠ s) hv hp
  have h₁ := correct_sign (not_not.mp hx)
  have h₂ := correct_sign (not_not.mp hy)
  rw [lin_opposite] at h₂
  have hbound : |lin v x| ≤ s * t := by
    have habs : |s * lin v x| = |lin v x| := by rw [abs_mul, hs, one_mul]
    rw [← habs, abs_le]
    constructor <;> linarith only [h₁, h₂]
  refine ⟨(abs_nonneg _).trans hbound, hx2.trans ?_⟩
  rw [← sq_abs (lin v x)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbound _) (by norm_num)

#print axioms fourth
#print axioms margin
end
end Chow.Exact
