import WFourier
import WThin

/-! Higher moments of a restriction failure probability after a second thinning. -/
namespace Witness
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

theorem jensen_pow {X : Type} [Fintype X] (w t : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (ht : ∀ x, 0 ≤ t x) (h : ℕ) :
    (∑ x, w x * t x)^h ≤ ∑ x, w x * (t x)^h := by
  let a := ∑ x, w x * t x
  have ha : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (hw x) (ht x)
  induction h with
  | zero => simp [h1]
  | succ h ih =>
    -- Centering at the mean avoids any restriction on the support of the weights.
    have point (x : X) : w x * t x^h * a + w x * t x * a^h ≤
        w x * t x^(h+1) + w x * (a * a^h) := by
      have pos : 0 ≤ (t x - a) * (t x^h - a^h) := by
        rcases le_total a (t x) with le | le
        · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (pow_le_pow_left₀ ha le h))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le)
            (sub_nonpos.mpr (pow_le_pow_left₀ (ht x) le h))
      rw [pow_succ]
      nlinarith only [mul_nonneg (hw x) pos]
    have avg := sum_le_sum (s := univ) fun x _ => point x
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, h1, one_mul] at avg
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih ha).trans (le_of_add_le_add_right avg)

theorem bad_power {D h : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (f : Fn ι) {p q ε u : ℝ} (hp : 0 ≤ p) (hpu : p ≤ 1) (hq : 0 ≤ q) (hqu : q ≤ 1)
    (hd : (D.choose k : ℝ) * (2*q)^k ≤ u)
    (he : (∑ x, fair ι * ∑ R, mask p R * bad f D x R) ≤ ε) :
    (∑ x, fair ι * (∑ R, mask (p*q) R * bad f (k-1) x R)^h) ≤ u^h + ε := by
  have hu : 0 ≤ u := le_trans (by positivity) hd
  have bound (x : Bits ι) :
      (∑ R, mask (p*q) R * bad f (k-1) x R)^h ≤ u^h + ∑ R, mask p R * bad f D x R := by
    let t (R : Finset ι) := ∑ T, mask q T * bad f (k-1) x (R ∩ T)
    have tn (R : Finset ι) : 0 ≤ t R := by
      apply sum_nonneg
      intro T _
      exact mul_nonneg (mask_nn hq hqu T) (by unfold bad; split <;> norm_num)
    have point (R : Finset ι) : t R ^ h ≤ u^h + bad f D x R := by
      by_cases good : Easy f x R D
      · have aux := thin_easy good (k-1) hq hqu
        rw [Nat.sub_add_cancel hk] at aux
        rw [bad, if_pos good, add_zero]
        exact pow_le_pow_left₀ (tn R) (aux.trans hd) h
      · have one : t R ≤ 1 := by
          refine le_trans ?_ (mask_total ι q).le
          apply sum_le_sum
          intro T _
          exact mul_le_of_le_one_right (mask_nn hq hqu T) (by unfold bad; split <;> norm_num)
        rw [bad,if_neg good]
        exact (pow_le_of_le_one (tn R) one (by omega : h ≠ 0)).trans
          (one.trans (le_add_of_nonneg_left (pow_nonneg hu h)))
    rw [← mask_thin p q (bad f (k-1) x)]
    refine (jensen_pow (mask p) t (mask_nn hp hpu) (mask_total ι p) tn h).trans ?_
    refine (sum_le_sum fun R _ =>
      mul_le_mul_of_nonneg_left (point R) (mask_nn hp hpu R)).trans_eq ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,mask_total,one_mul]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (fair_nn ι)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,fair_total,one_mul]
  exact add_le_add le_rfl he

#print axioms jensen_pow
#print axioms bad_power
end Witness
