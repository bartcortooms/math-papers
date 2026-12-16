import DLGram
import DLSpectral
import DLProb

/-! The common Fourier tail estimate for an entire list. Each mask reads
only the winning index. A single depth bound thus controls all masks on
each restriction, and their total squared mass is a binomial coefficient. -/

namespace DL
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

private theorem tau_lower (hw : 1 ≤ w) (q : ℝ) (hq : 0 < q ∧ q < 1) :
    Real.exp (1 / (512*(w:ℝ))) ≤ 1 + tau (1/(128*(w:ℝ))) q := by
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0:ℝ) < w := by linarith
  have hq0 := hq.1
  have hq1 := sub_pos.mpr hq.2
  have ht : 1 / (256*(w:ℝ)) ≤ tau (1/(128*(w:ℝ))) q := by
    have hmin : q*(1-q) ≤ min q (1-q) :=
      le_min (mul_le_of_le_one_right hq0.le (by linarith))
        (mul_le_of_le_one_left hq1.le hq.2.le)
    unfold tau star
    field_simp
    linarith
  refine le_trans ?_ (add_le_add_right ht 1)
  have hy : 0 < 1 + 1 / (256*(w:ℝ)) := by positivity
  apply (Real.le_log_iff_exp_le hy).mp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hy)
  field_simp
  nlinarith

omit [Fintype α] [DecidableEq α] in
private theorem tail_weight (hw : 1 ≤ w) (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (d : ℕ) (S : Finset α) (hS : d ≤ S.card) :
    Real.exp ((d:ℝ) / (512*w)) ≤ ∏ i ∈ S, (1 + tau (1/(128*(w:ℝ))) (p i)) := by
  have hw0 : (0:ℝ) < w := by exact_mod_cast hw
  calc
    _ ≤ Real.exp ((S.card:ℝ) * (1 / (512*w))) := by
      rw [mul_one_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by exact_mod_cast hS) (by positivity))
    _ = ∏ _i ∈ S, Real.exp (1/(512*(w:ℝ))) := by rw [Real.exp_nat_mul, prod_const]
    _ ≤ _ := prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ =>
      tau_lower hw (p i) (hp i)

private theorem beta_sq (d w : ℕ) :
    Real.exp ((d:ℝ) / (512*w)) *
      (Real.sqrt 2 * Real.exp (-(d:ℝ) / (1024*w)))^2 = 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq, ← Real.exp_add, mul_left_comm,
    ← Real.exp_add, show (d:ℝ)/(512*w)+(-(d:ℝ)/(1024*w)+ -(d:ℝ)/(1024*w)) = 0 by ring,
    Real.exp_zero, mul_one]

/-- The mask and the output are both determined by the winner.
They can therefore use the very same degree bound. -/
private theorem after_restriction (R : Rules α m w) (r : Res α) (l : ℕ)
    (hl : GoodDegree R r l) (f : Fin m → ℝ) :
    (∑ S : Finset α, (2:ℝ)^S.card *
      (walsh (fun x => f (R.win (fill r x))) S)^2) ≤
    2^l * ∑ x, law (fun _ => 1/2) x * (f (R.win (fill r x)))^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (walsh_bessel (fun x => f (R.win (fill r x)))) (by positivity : 0 ≤ (2:ℝ)^l))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rcases le_or_gt S.card l with hs|hs
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (sq_nonneg _)
  · simp [hl f S hs]

/-- Energy comparison for an arbitrary real labelling of the list. -/
private theorem one_tail (R : Rules α m w) (hw : 1 ≤ w)
    (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hn : ∀ r, 0 ≤ rlaw (1/(128*(w:ℝ))) p r)
    (d D : ℕ) (L : Res α → ℕ) (hL : ∀ r, GoodDegree R r (L r))
    (f : Fin m → ℝ) :
    Real.exp ((d:ℝ)/(512*w)) * (∑ S : Finset α,
      if d < S.card ∧ S.card ≤ D then (fc (law p) p (fun x => f (R.win x)) S)^2 else 0) ≤
    ∑ r : Res α, (rlaw (1/(128*(w:ℝ))) p r * (2:ℝ)^(L r)) *
      ∑ x, law (fun _ => 1/2) x * (f (R.win (fill r x)))^2 := by
  let ρ := 1/(128*(w:ℝ))
  calc
    _ ≤ ∑ S : Finset α, (fc (law p) p (fun x => f (R.win x)) S)^2 *
        ∏ i ∈ S, (1+tau ρ (p i)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro S _
      split
      · next hs =>
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (tail_weight hw p hp d S hs.1.le) (sq_nonneg _)
      · rw [mul_zero]
        exact mul_nonneg (sq_nonneg _) ((Real.exp_pos _).le.trans
          (tail_weight hw p hp 0 S (Nat.zero_le _)))
    _ = _ := (energy p hp ρ (fun x => f (R.win x))).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (after_restriction R r (L r) (hL r) f) (hn r)

/-- Product-law estimate for the marked Fourier coefficients of the winning rule.
The moment bound for the common tree is the only use of switching. -/
theorem second_budget (R : Rules α m w) (hw : 1 ≤ w)
    (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (b : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1) (d D : ℕ)
    (L : Res α → ℕ) (hL : ∀ r, GoodDegree R r (L r))
    (hM : (∑ r, rlaw (1/(128*(w:ℝ))) p r * (2:ℝ)^(L r)) ≤ 2) :
    budget (law p) p (fun x => R.vars (R.win x)) (fun x => b (R.win x)) d D w
      (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))) := by
  intro i
  have hn := rlaw_nonneg hw p hp
  let μ (r : Res α) := rlaw (1/(128*(w:ℝ))) p r * (2:ℝ)^(L r)
  let F (A : Finset α) (j : Fin m) := if A ⊆ R.vars j then b j else 0
  let U := law (fun _ : α => 1/2)
  have nn : ∀ x, 0 ≤ U x := law_nonneg _ (by intros; norm_num)
  have ht : ∑ x, U x = 1 := local_total _ _ _ (law_local _ 0)
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((d:ℝ)/(512*w)))
  rw [← mul_assoc, beta_sq, ← sum_filter]
  calc
    _ ≤ ∑ A ∈ (univ : Finset (Finset α)).filter (fun A => A.card = i),
        ∑ r : Res α, μ r * ∑ x, U x * (F A (R.win (fill r x)))^2 := by
      rw [mul_sum]
      exact sum_le_sum fun A _ => one_tail R hw p hp hn d D L hL (F A)
    _ ≤ ∑ r, μ r * (w.choose i : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro r _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn r) (by positivity))
      have ht' := masked_mass U nn ht (fun x => R.vars (R.win (fill r x)))
        (fun x => b (R.win (fill r x))) w i (fun x => R.width _) (fun x => hb _)
      rw [← sum_filter] at ht'
      exact ht'
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)


#print axioms second_budget

end
end DL
