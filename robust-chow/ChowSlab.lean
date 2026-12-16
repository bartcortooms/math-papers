import ChowInterfaces
import ChowAnti

/-!
Quantile form of robust Chow. The compressed score separates the outer slab.
Its second moment controls the contribution of the exceptional set, and
its correlation with the discrepancy is a linear combination of Chow coefficients.
-/
namespace Chow
noncomputable section
open Finset
namespace SlabProof

open Classical in
private def mark (p : Prop) : ℝ := if p then 1 else 0

private lemma mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> norm_num

private lemma mark_sq (p : Prop) : (mark p)^2 = mark p := by
  unfold mark
  split <;> norm_num

private lemma margin (s t u : ℝ) (p : Prop) (hu : |u| ≤ 1)
    (ht : ¬p → (|s| ≤ 1 → t = s) ∧ (1 ≤ s → 1 ≤ t) ∧ (s ≤ -1 → t ≤ -1)) :
    |sgn s - u| ≤ (sgn s - u) * t + 2 * mark (|s| < 1) +
        2 * mark p + 2 * (|t| * mark p) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have hd : |sgn s - u| ≤ 2 := by
    rw [abs_le]
    unfold sgn
    split <;> constructor <;> linarith
  by_cases hp : p
  · have hh : -(2 * |t|) ≤ (sgn s - u) * t := by
      apply le_trans _ (neg_abs_le _)
      rw [abs_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    rw [show mark p = 1 by simp [mark, hp]]
    linarith [mark_nonneg (|s| < 1)]
  obtain ⟨hts, htp, htn⟩ := ht hp
  rw [show mark p = 0 by simp [mark, hp], mul_zero, mul_zero, mul_zero,
      add_zero, add_zero]
  by_cases h : |s| < 1
  · rw [show mark (|s| < 1) = 1 by simp [mark, h], hts h.le]
    have hn : 0 ≤ (sgn s - u) * s := by
      unfold sgn
      split
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith
  rw [show mark (|s| < 1) = 0 by simp [mark, h], mul_zero, add_zero]
  unfold sgn
  by_cases hs : s < 0
  · rw [if_pos hs, abs_of_nonpos (by linarith : -1 - u ≤ 0)]
    rw [abs_of_neg hs] at h
    have := htn (by linarith)
    nlinarith
  rw [if_neg hs, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
  rw [abs_of_nonneg (le_of_not_gt hs)] at h
  have := htp (by linarith)
  nlinarith

private lemma power_slack (L n : ℕ) (hL : 1000 ≤ L) (hn : 300 ≤ n) :
    (L:ℝ)^(200*L) / (L:ℝ)^(n*L) ≤ (err L)^2 := by
  have hl : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hl' : (0:ℝ) < L := by linarith
  rw [err, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_mul]
  calc
    _ ≤ (L:ℝ)^(200*L) * (L:ℝ)^(L*2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl _) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      apply pow_le_pow_right₀ (by linarith)
      exact le_trans (show 200 * L + L * 2 ≤ 300 * L by omega) (Nat.mul_le_mul_right L hn)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma cauchy (f g : Cube ι → ℝ) :
    (avg fun x => f x * g x)^2 ≤ (avg fun x => (f x)^2) * (avg fun x => (g x)^2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, sq (Fintype.card (Cube ι) : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

private lemma bad_moment (b : ι → ℝ) (bad : Cube ι → Prop) (L : ℕ)
    (hL : 1000 ≤ L) (hb : energy b ≤ (L:ℝ)^(200*L))
    (hbad : prob bad ≤ 1 / (L:ℝ)^(1000*L)) :
    avg (fun x => |lin b x| * mark (bad x)) ≤ err L := by
  have h := cauchy (fun x => |lin b x|) (fun x => mark (bad x))
  have hs : avg (fun x => |lin b x|^2) = energy b := by
    simp only [avg, sq_abs]
    simp only [sq]
    rw [AntiProof.second, mul_div_cancel_left₀ _ (by positivity)]
  simp only [hs, mark_sq] at h
  have hpos : 0 ≤ prob bad :=
    div_nonneg (sum_nonneg fun x _ => mark_nonneg (bad x)) (by positivity)
  have hprod : energy b * prob bad ≤ (err L)^2 := by
    refine (mul_le_mul hb hbad hpos (by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one]
    exact power_slack L 1000 hL (by omega)
  have he : 0 ≤ err L := by unfold err; positivity
  exact le_of_sq_le_sq (h.trans hprod) he

lemma correlation (D : Cube ι → ℝ) (b : ι → ℝ) :
    avg (fun x => D x * lin b x) = ∑ i, b i * corr D i := by
  simp only [avg, corr, lin, mul_sum, ← mul_div_assoc]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

lemma lower (a b : ι → ℝ) (bad : Cube ι → Prop) (g : Cube ι → ℝ)
    (L : ℕ) (hL : 1000 ≤ L) (hg : ∀ x, |g x| ≤ 1)
    (hint : prob (fun x => |lin a x| < 1) ≤ err L)
    (hb : energy b ≤ (L:ℝ)^(200*L)) (hbad : prob bad ≤ 1 / (L:ℝ)^(1000*L))
    (ht : ∀ x, ¬bad x →
       (|lin a x| ≤ 1 → lin b x = lin a x) ∧
       (1 ≤ lin a x → 1 ≤ lin b x) ∧ (lin a x ≤ -1 → lin b x ≤ -1)) :
    let D : Cube ι → ℝ := fun x => sgn (lin a x) - g x
    8 * err L ≤ avg (fun x => |D x|) →
    err L ≤ avg (fun x => D x * lin b x) := by
  intro D hD
  have hl : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hp : prob bad ≤ err L := by
    apply hbad.trans
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by norm_num) hl L).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := (univ : Finset (Cube ι))) (fun x _ =>
      margin (lin a x) (lin b x) (g x) (bad x) (hg x) (ht x)))
    (show (0:ℝ) ≤ Fintype.card (Cube ι) by positivity)
  simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] at h
  change avg (fun x => |D x|) ≤ avg (fun x => D x * lin b x) +
    2 * prob (fun x => |lin a x| < 1) + 2 * prob bad +
    2 * avg (fun x => |lin b x| * mark (bad x)) at h
  have he : 0 ≤ err L := by unfold err; positivity
  linarith only [h, he, hD, hint, hp, bad_moment b bad L hL hb hbad]

private lemma transfer (D : Cube ι → ℝ) (b : ι → ℝ) (L : ℕ)
    (hL : 1000 ≤ L) (hb : energy b ≤ (L:ℝ)^(200*L))
    (hlower : err L ≤ avg (fun x => D x * lin b x)) :
    1 ≤ (L:ℝ)^(300*L) * energy (corr D) := by
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : 0 ≤ err L := by unfold err; positivity
  have hc : 0 ≤ energy (corr D) := sum_nonneg fun _ _ => sq_nonneg _
  rw [correlation] at hlower
  have h : (L:ℝ)^(200*L) / (L:ℝ)^(300*L) ≤ (L:ℝ)^(200*L) * energy (corr D) :=
    calc
      _ ≤ (err L)^2 := power_slack L 300 hL le_rfl
      _ ≤ (∑ i, b i * corr D i)^2 := pow_le_pow_left₀ he hlower 2
      _ ≤ energy b * energy (corr D) := sum_mul_sq_le_sq_mul_sq univ b (corr D)
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hc
  rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm (energy (corr D))] at h
  exact le_of_mul_le_mul_left ((mul_one _).le.trans h) (by positivity)

end SlabProof

theorem slab_chow : Compression → SlabChow := by
  intro hcompress ι _ _ a g L hL hg hslab hint D hD
  obtain ⟨b, bad, hb, hbad, ht⟩ := hcompress ι a L hL hslab
  exact SlabProof.transfer D b L hL hb
    (SlabProof.lower a b bad g L hL hg hint hb hbad ht hD)

#print axioms Chow.slab_chow
end
end Chow
