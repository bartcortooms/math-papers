import ChowTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite small-ball inequality. Clipping a linear form gives a bounded test
whose discrete derivatives detect every coefficient on the central interval.
-/
namespace Chow
noncomputable section
open Finset
namespace AntiProof

private def cut (r t : ℝ) : ℝ := max (-r) (min r t)

private lemma cut_mono (r : ℝ) : Monotone (cut r) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private lemma cut_neg (r t : ℝ) (hr : 0 ≤ r) : cut r (-t) = -cut r t := by
  unfold cut
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma cut_sq (t : ℝ) : (cut 1 t)^2 = min (t^2) 1 := by
  unfold cut
  rcases le_total t (-1) with ht | ht
  · rw [max_eq_left (le_trans (min_le_right _ _) ht), min_eq_right]
    · ring
    · nlinarith
  rcases le_total t 1 with ht' | ht'
  · rw [min_eq_right ht', max_eq_right ht, min_eq_left]
    nlinarith
  rw [min_eq_left ht', max_eq_right (by norm_num : -(1:ℝ) ≤ 1), min_eq_right]
  · ring
  · nlinarith

private lemma cut_two_sq (t : ℝ) : (cut 2 t)^2 ≤ 4 := by
  have h₁ : -2 ≤ cut 2 t := le_max_left _ _
  have h₂ : cut 2 t ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  nlinarith

private lemma step (u d : ℝ) :
    (if |u| ≤ 1 then 1 else 0 : ℝ) * (cut 1 d)^2 ≤
      cut 1 d * (cut 2 u - cut 2 (u - 2*d)) := by
  by_cases hu : |u| ≤ 1
  · rw [if_pos hu, one_mul, sq]
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    have hu' : cut 2 u = u :=
      (congrArg (max (-2)) (min_eq_right (by linarith : u ≤ 2))).trans
        (max_eq_right (by linarith))
    rw [hu']
    rcases le_total 0 d with hd | hd
    · apply mul_le_mul_of_nonneg_left
      · apply le_sub_comm.mpr
        have hh₁ : cut 1 d ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        exact max_le (by linarith)
          (le_trans (min_le_right _ _) (by
            have hh : cut 1 d ≤ d := max_le (by linarith) (min_le_right _ _)
            linarith))
      · exact le_max_of_le_right (le_min zero_le_one hd)
    · apply mul_le_mul_of_nonpos_left
      · apply sub_le_comm.mpr
        apply le_max_of_le_right
        apply le_min
        · linarith [show -1 ≤ cut 1 d from le_max_left _ _]
        · have hh : d ≤ cut 1 d := le_max_of_le_right (le_min (by linarith) le_rfl)
          linarith
      · exact max_le (by norm_num) (le_trans (min_le_right _ _) hd)
  rw [if_neg hu, zero_mul]
  rcases le_total 0 d with hd | hd
  · exact mul_nonneg (le_max_of_le_right (le_min zero_le_one hd))
      (sub_nonneg.mpr (cut_mono _ (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (max_le (by norm_num) (le_trans (min_le_right _ _) hd))
      (sub_nonpos.mpr (cut_mono _ (by linarith)))

variable {ι : Type} [DecidableEq ι]

private def toggle (i : ι) (x : Cube ι) : Cube ι :=
  fun j => if j = i then !(x j) else x j

private lemma toggle_bij (i : ι) : Function.Bijective (toggle i) := by
  apply Function.Involutive.bijective
  intro x
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private lemma bit_toggle (i : ι) (x : Cube ι) :
    bit (toggle i x i) = -bit (x i) := by
  cases h : x i <;> simp [toggle, h, bit, zi]

variable [Fintype ι]

private lemma lin_toggle (a : ι → ℝ) (i : ι) (x : Cube ι) :
    lin a x - lin a (toggle i x) = 2 * (a i * bit (x i)) := by
  unfold lin
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [bit_toggle]
    ring
  · intro j _ hj
    simp [toggle, hj]
  · simp

private lemma pairing (b : ι → ℝ) (f : Cube ι → ℝ) :
    ∑ i, ∑ x, b i * bit (x i) * (f x - f (toggle i x)) =
      2 * ∑ x, lin b x * f x := by
  simp only [lin, sum_mul]
  rw [sum_comm (s := (univ : Finset (Cube ι))), mul_sum]
  apply sum_congr rfl
  intro i _
  have h := (toggle_bij i).sum_comp (fun x => b i * bit (x i) * f x)
  simp only [bit_toggle, mul_neg, neg_mul, sum_neg_distrib] at h
  simp only [mul_sub, sum_sub_distrib]
  linarith

lemma second (b : ι → ℝ) :
    ∑ x, lin b x * lin b x = (Fintype.card (Cube ι) : ℝ) * energy b := by
  have h := pairing b (lin b)
  have H (i : ι) (x : Cube ι) :
      b i * bit (x i) * (lin b x - lin b (toggle i x)) = 2 * (b i)^2 := by
    rw [lin_toggle]
    cases hxi : x i <;> simp [bit, zi] <;> ring
  simp only [H, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  unfold energy
  linarith

private lemma central (a : ι → ℝ) :
    (Fintype.card (Cube ι) : ℝ) * prob (fun x => |lin a x| ≤ 1) =
      ∑ x, (if |lin a x| ≤ 1 then 1 else 0 : ℝ) := by
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  rw [prob, avg, mul_div_cancel₀ _ hn]

private lemma central_pairing (a : ι → ℝ) :
    (Fintype.card (Cube ι) : ℝ) * prob (fun x => |lin a x| ≤ 1) *
        energy (fun i => cut 1 (a i)) ≤
      2 * ∑ x, lin (fun i => cut 1 (a i)) x * cut 2 (lin a x) := by
  rw [central, ← pairing (fun i => cut 1 (a i)) (fun x => cut 2 (lin a x)), energy,
      mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  have h := step (lin a x) (a i * bit (x i))
  have he : lin a x - 2 * (a i * bit (x i)) = lin a (toggle i x) := by
    linarith [lin_toggle a i x]
  have hb : cut 1 (a i * bit (x i)) = cut 1 (a i) * bit (x i) := by
    cases hxi : x i <;> simp [bit, zi, cut_neg _ _ zero_le_one]
  have hs : (cut 1 (a i) * bit (x i))^2 = (cut 1 (a i))^2 := by
    cases hxi : x i <;> simp [bit, zi]
  rwa [he, hb, hs] at h

theorem small_ball (a : ι → ℝ) :
    prob (fun x => |lin a x| ≤ 1)^2 * (∑ i, min ((a i)^2) 1) ≤ 16 := by
  let b := fun i => cut 1 (a i)
  let p := prob (fun x => |lin a x| ≤ 1)
  have hp : 0 ≤ p := by
    unfold p prob avg
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  have hn : (0:ℝ) < Fintype.card (Cube ι) := by positivity
  have hb : ∑ i, min ((a i)^2) 1 = energy b :=
    sum_congr rfl fun i _ => (cut_sq (a i)).symm
  rw [hb]
  apply le_of_mul_le_mul_left _ hn
  have h := mul_le_mul_of_nonneg_left (central_pairing a) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hp)
  have hupper :
      ∑ x, (4*p * (lin b x * cut 2 (lin a x))) ≤
        ∑ x, (p^2 * (lin b x * lin b x) + 16) := by
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (p * lin b x - 2 * cut 2 (lin a x)), cut_two_sq (lin a x)]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, second, sum_const, card_univ,
      nsmul_eq_mul] at hupper
  change _ * (p^2 * energy b) ≤ _
  change 2*p * (_ * p * energy b) ≤ 2*p * (2 * ∑ x, lin b x * cut 2 (lin a x)) at h
  linarith only [h, hupper]

end AntiProof

theorem anti : Anti := by
  intro ι _ _ a L hL hp
  let E := ∑ i, min ((a i)^2) 1
  have hE : 0 ≤ E := sum_nonneg fun _ _ => le_min (sq_nonneg _) zero_le_one
  have herr : 0 < err L := by unfold err; positivity
  have h : (err L)^2 * E ≤ 16 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ herr.le hp 2) hE).trans
      (AntiProof.small_ball a)
  rw [err, div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)] at h
  apply h.trans
  rw [← pow_mul, show (16:ℝ) = 2^4 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms Chow.anti
end
end Chow
