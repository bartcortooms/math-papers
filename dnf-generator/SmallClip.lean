import SmallBase
import Mathlib.Tactic.LinearCombination

/-! Soft thresholding a family of approximately orthogonal correlations
restores Bessel's inequality with no dependence on the family size. -/

namespace DL
open Finset DLBessel
noncomputable section

private def soft (t c : ℝ) : ℝ :=
  if |c| ≤ t then 0 else if 0 ≤ c then c - t else c + t

private theorem soft_close (t c : ℝ) (ht : 0 ≤ t) : |c - soft t c| ≤ t := by
  unfold soft
  split
  · simpa only [sub_zero]
  · split
    · rw [sub_sub_cancel, abs_of_nonneg ht]
    · rw [show c - (c+t) = -t by ring, abs_neg, abs_of_nonneg ht]

private theorem soft_dot (t c : ℝ) :
    soft t c * c = (soft t c)^2 + t * |soft t c| := by
  unfold soft
  split
  · simp
  next h =>
    split
    next hc =>
      rw [abs_of_nonneg hc] at h
      rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp h).le)]
      ring
    next hc =>
      rw [abs_of_neg (not_le.mp hc)] at h
      rw [abs_of_nonpos (show c + t ≤ 0 by linarith)]
      ring

section Abstract
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

private theorem gram_cost (P : X → ℝ) (z : I → X → ℝ) (a : I → ℝ) (t : ℝ)
    (hg : ∀ i j, |pair P (z i) (z j) - (if i = j then 1 else 0)| ≤ t^2) :
    pair P (expand z a) (expand z a) ≤
      (∑ i, (a i)^2) + (t * ∑ i, |a i|)^2 := by
  have one (i j : I) :
      a i * (a j * pair P (z i) (z j)) ≤
        (if i = j then (a i)^2 else 0) + t^2 * |a i| * |a j| := by
    have err := le_abs_self (a i * a j *
      (pair P (z i) (z j) - (if i = j then 1 else 0)))
    rw [abs_mul, abs_mul] at err
    have step := err.trans (mul_le_mul_of_nonneg_left (hg i j) (by positivity))
    by_cases h : i = j
    · subst j
      simp only [if_true] at step ⊢
      linarith only [step]
    · simp only [if_neg h] at step ⊢
      linarith only [step]
  have ha : t^2 * (∑ i, |a i|) = ∑ i, t^2 * |a i| := by rw [mul_sum]
  rw [pair_expand, mul_pow, sq (∑ i, |a i|), ← mul_assoc, ha, sum_mul,
      ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hs : pair P (expand z a) (z i) = pair P (z i) (expand z a) := by
    unfold pair
    apply sum_congr rfl
    intro x _
    rw [mul_comm (expand z a x)]
  rw [hs, pair_expand, mul_sum, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => one i j)
  simpa only [sum_add_distrib, sum_ite_eq, mem_univ, if_true] using h

private theorem soft_energy (P g : X → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hm : pair P g g ≤ 1) (z : I → X → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hg : ∀ i j, |pair P (z i) (z j) - (if i = j then 1 else 0)| ≤ t^2) :
    (∑ i, (soft t (pair P g (z i)))^2) ≤ pair P g g := by
  let a := fun i => soft t (pair P g (z i))
  let f := expand z a
  let B := ∑ i, (a i)^2
  let y := t * ∑ i, |a i|
  have hy : 0 ≤ y := mul_nonneg ht (sum_nonneg fun _ _ => abs_nonneg _)
  have he : pair P f f ≤ B + y^2 := gram_cost P z a t hg
  have hd : pair P g f = B + y := by
    unfold f B y
    rw [pair_expand, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => soft_dot _ _
  have hc : 0 ≤ (1+y)^2 * pair P g g - 2*(1+y) * pair P g f + pair P f f := by
    unfold pair
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    convert mul_nonneg (hn x) (sq_nonneg ((1+y)*g x - f x)) using 1
    ring
  rw [hd] at hc
  change B ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 2*y by positivity)
  linear_combination hc + he + (mul_le_mul_of_nonneg_left hm (sq_nonneg y)) + 2 * hy

end Abstract

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem fair_sq (S : Finset α) (x : Bits α) :
    char fair S x * char fair S x = 1 := by
  unfold char
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold xi fair
  rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt (by norm_num)]
  cases x i <;> norm_num [bit]

private theorem fair_gram (P : Bits α → ℝ) (D : ℕ) (t : ℝ) (hm : ∑ x, P x = 1)
    (hp : biasAt P D t) (S T : Finset α) (hs : S.card ≤ D) (ht : T.card ≤ D) :
    |pair P (char fair S) (char fair T) - (if S = T then 1 else 0)| ≤ t^2 := by
  by_cases h : S = T
  · subst T
    simp only [if_true, pair, fair_sq, mul_one, hm, sub_self, abs_zero]
    exact sq_nonneg _
  rw [if_neg h, sub_zero]
  let U := (S ∪ T) \ (S ∩ T)
  have hu : U.Nonempty := by
    apply sdiff_nonempty.mpr
    intro hsub
    exact h (Subset.antisymm
      (fun i hi => (mem_inter.mp (hsub (mem_union_left T hi))).2)
      (fun i hi => (mem_inter.mp (hsub (mem_union_right S hi))).1))
  have card : U.card ≤ 2*D :=
    (card_le_card sdiff_subset).trans ((card_union_le S T).trans (by omega))
  have he (x : Bits α) : char fair S x * char fair T x = char fair U x := by
    have hsub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
    have hz := fair_sq (S ∩ T) x
    unfold char at hz ⊢
    rw [← prod_union_inter, ← prod_sdiff hsub, mul_assoc, hz, mul_one]
  simpa only [pair, he, fc, one_mul] using hp U hu card

private theorem soft_block (P : Bits α → ℝ) (g : Bits α → ℝ) (d D : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hn : ∀ x, 0 ≤ P x) (hm : ∑ x, P x = 1)
    (hp : biasAt P D t) (hb : ∀ x, |g x| ≤ 1) :
    (∑ S : Finset α, if d < S.card ∧ S.card ≤ D then
      (soft t (fc P fair g S))^2 else 0) ≤ ∑ x, P x * g x ^ 2 := by
  let F := (univ : Finset (Finset α)).filter fun S => d < S.card ∧ S.card ≤ D
  let z := fun (S : ↥F) => char fair S.val
  have gram (S T : ↥F) :
      |pair P (z S) (z T) - (if S = T then 1 else 0)| ≤ t^2 := by
    simpa only [Subtype.val_inj, z] using fair_gram P D t hm hp S.val T.val
      (mem_filter.mp S.property).2.2 (mem_filter.mp T.property).2.2
  have gm : pair P g g ≤ 1 := by
    refine le_trans (sum_le_sum ?_) hm.le
    intro x _
    apply mul_le_of_le_one_right (hn x)
    rw [← sq]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have b := soft_energy P g hn gm z t ht gram
  rw [← sum_filter, ← sum_attach]
  simpa only [pair, fc, z, sq] using b

/-- Each marked coefficient moves by at most t. All clipped coefficients
within the relevant band obey the original Bessel budget. -/
theorem clip_budget (P : Bits α → ℝ) (T : Bits α → Finset α) (b : Bits α → ℝ)
    (d D w : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : ∀ x, 0 ≤ P x) (hm : ∑ x, P x = 1)
    (hp : biasAt P D t) (hT : ∀ x, (T x).card ≤ w) (hb : ∀ x, |b x| ≤ 1) :
    ∃ a : Finset α → Finset α → ℝ, budgetOf a d D w 1 ∧
      (∀ A S, |fc P fair (masked T b A) S - a A S| ≤ t) ∧
      (∀ S, S.Nonempty → S.card ≤ D → fc P fair b S = 0 ∨ |fc P fair b S| ≤ t →
        a ∅ S = 0) := by
  refine ⟨fun A S => soft t (fc P fair (masked T b A) S), ?_, fun _ _ => soft_close _ _ ht, ?_⟩
  · intro i
    rw [one_pow, one_mul]
    refine le_trans ?_ (masked_mass P hn hm T b w i hT hb)
    apply sum_le_sum
    intro A _
    by_cases h : A.card = i
    · rw [if_pos h, if_pos h]
      apply soft_block P _ d D t ht hn hm hp
      intro x
      unfold masked
      split
      · exact hb x
      · simp
    · simp [h]
  · intro S _ _ hs
    have he : |fc P fair b S| ≤ t := hs.elim (fun h => by rw [h, abs_zero]; exact ht) id
    change soft t (fc P fair (masked T b ∅) S) = 0
    rw [show masked T b ∅ = b by ext x; simp [masked]]
    exact if_pos he

#print axioms clip_budget

end
end DL
