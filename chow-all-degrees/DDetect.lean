import DDigitTarget
import DMean
import DPoly
import QDetectScalar

/-! A degree-preserving test for a digital score. The approximation
needs to be correct only on the support of the discrepancy. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace DigitalProof

private theorem digital_bound {θ : Type} [Fintype θ] {B : ℝ} (hB : 4 ≤ B)
    {U b : θ → ℝ} (hb : ∀ j, 1 ≤ b j)
    (hcount : ((Fintype.card θ : ℝ) + 1)^Fintype.card θ ≤ B)
    (hprod : (∏ j, b j) ≤ B)
    (hU : ∀ j, |U j| ≤ B^24 * ((Fintype.card θ : ℝ) + 1)^Fintype.card θ * ∏ j, b j)
    (z : θ → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ b j) :
    |∑ j, (z j : ℝ) * U j| ≤ B^28 := by
  have hp : 0 < B := by linarith
  have hc : (Fintype.card θ : ℝ) ≤ B := by
    by_cases hn : Fintype.card θ = 0
    · simpa only [hn, Nat.cast_zero] using hp.le
    have h₁ : 1 ≤ (Fintype.card θ : ℝ) + 1 := by simp
    exact (le_add_of_nonneg_right zero_le_one).trans ((le_self_pow₀ h₁ hn).trans hcount)
  have hbj (j) : b j ≤ B := by
    have hm (i) : max (b i) 1 = b i := max_eq_left (hb i)
    exact (show b j ≤ ∏ i, b i by simpa only [hm] using le_prod_max_one (mem_univ j) b).trans hprod
  have hu (j) : |U j| ≤ B^26 := by
    apply (hU j).trans
    calc
      _ ≤ B^24 * B * B := mul_le_mul
        (mul_le_mul_of_nonneg_left hcount (by positivity)) hprod
        (prod_nonneg fun i _ => zero_le_one.trans (hb i)) (by positivity)
      _ = _ := by ring
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : θ, B * B^26 := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul ((hz j).trans (hbj j)) (hu j) (abs_nonneg _) hp.le
    _ = (Fintype.card θ : ℝ) * (B * B^26) := by simp
    _ ≤ B * (B * B^26) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = B^28 := by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma avg_div (f : Cube ι → ℝ) (c : ℝ) :
    avg (fun x => f x / c) = avg f / c := by
  rw [avg, avg, ← sum_div, div_right_comm]

private theorem estimate (p w R u q : Cube ι → ℝ) {B : ℝ} (hB : 4 ≤ B)
    (hw : wt w) (hm : 1 / B ≤ high p w) (hr : ms R ≤ B)
    (hq : ∀ x, |q x| ≤ B^28)
    (he : ∀ x, w x ≠ 0 → p x = R x + u x)
    (hclip : ∀ x, (|u x| ≤ B^24 → q x = u x) ∧ (B^24 ≤ u x → B^24 ≤ q x) ∧
      (u x ≤ -(B^24) → q x ≤ -(B^24))) :
    ms (fun x => R x + q x) ≤ B^60 ∧
    1 / B^2 ≤ avg (fun x => sgn (p x) * w x * (R x + q x)) := by
  have hp : 0 < B := by linarith
  have hr' : ms R ≤ B^6 := hr.trans (le_self_pow₀ (by linarith) (by decide))
  constructor
  · have hn := avg_mono (fun x => Q.Detector.square_bound (R := R x) (hq x))
    rw [avg_add, avg_scale, avg_const] at hn
    exact hn.trans ((add_le_add (mul_le_mul_of_nonneg_left hr' (by norm_num)) le_rfl).trans
      (Q.Detector.norm_budget hB))
  · have hpt (x : Cube ι) : (if 1 ≤ |p x| then w x else 0) ≤
        sgn (p x) * w x * (R x + q x) + (R x)^2 / B^14 := by
      have h := Q.Detector.pointwise (H := w x ≠ 0) (P := p x) (R := R x)
        hB le_rfl (hw x) (hq x) (fun hx => (div_one _).trans (he x hx)) (hclip x)
      have hout : (if w x ≠ 0 then 0 else w x) = 0 := by split <;> simp_all only [not_not]
      rwa [hout, mul_zero, add_zero] at h
    have hc := avg_mono hpt
    rw [avg_add, avg_div] at hc
    refine Q.Detector.correlation hB ((hm.trans hc).trans ?_)
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (div_le_div_of_nonneg_right hr' (by positivity))

end DigitalProof

open DigitalProof in
theorem digital_test : Q.Truncate → DigitalTest := by
  intro trunc ι _ _ d M p w hM hw hm hd
  obtain ⟨θ, _, _, V, b, Z, R, hb, hz, hcount, hprod, hpolyZ, hpolyR, hr, he⟩ := hd
  let B := (2:ℝ)^M
  have hB : 4 ≤ B := (show (4:ℝ) ≤ 2^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hM)
  obtain ⟨U, hU, hclip⟩ := trunc θ V b (B^24) (by unfold B; positivity) hb
  let u := fun x => ∑ j, (Z x j : ℝ) * V j
  let q := fun x => ∑ j, (Z x j : ℝ) * U j
  have hq : Poly d q := by
    have h := Poly.sum univ (fun j x => U j * (Z x j : ℝ))
      (fun j _ => Poly.scale (U j) (hpolyZ j))
    simpa only [q, mul_comm (U _) _] using h
  obtain ⟨hn, hc⟩ := estimate p w R u q hB hw hm hr
    (fun x => digital_bound hB hb hcount hprod hU _ (hz x)) he (fun x => hclip _ (hz x))
  refine ⟨_, Poly.add hpolyR hq, hn.trans ?_, le_trans ?_ hc⟩
  · unfold B
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · unfold B err
    rw [← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem terminal : Digitize → DigitalTest → Terminal := by
  intro dig test d hd
  obtain ⟨a, ha, hab, h⟩ := dig d hd
  refine ⟨a+1, by omega, by omega, ?_⟩
  intro ι _ _ B D H F p w q r P Y hB hD ht hg
  have hcost : 4 * D ≤ expcost a B D := by
    have hlarge : 4 ≤ B^a :=
      (show 4 ≤ B by omega).trans (le_self_pow₀ (by omega) (by omega))
    exact (Nat.mul_le_mul_right D hlarge).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hbound : 60 * expcost a B D ≤ expcost (a+1) B D := by
    apply (Nat.mul_le_mul_right (expcost a B D) (show 60 ≤ B by omega)).trans
    unfold expcost
    rw [pow_succ']
    exact (by simp only [Nat.mul_assoc]; exact le_rfl)
  have he : err (expcost a B D) ≤ err (4*D) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcost)
  obtain ⟨T, hp, hn, hc⟩ := test ι d (expcost a B D) p (mask w P) (by omega)
    ht.weights (he.trans ht.mass) (h ι B D H F p w q r P Y hB hD ht hg)
  refine ⟨T, hp, hn.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hbound)), ?_⟩
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hbound)) hc

#print axioms digital_test
#print axioms terminal

end
end Chow.Deg
