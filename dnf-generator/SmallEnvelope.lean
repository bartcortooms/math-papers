import SmallBase
import DLProb
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
The expected Walsh coefficient after a random fair restriction is the original
coefficient times the probability that its support survives. Applying this
identity to all winner indicators at once gives a common absolute bound for
arbitrary labellings, including all the witness masks.
-/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

private def site (ρ : ℝ) (P : Prop) [Decidable P] (a : Bool) (r : Option Bool)
    (x : Bool) : ℝ :=
  if r.getD x = a then rm ρ (1/2) r * bm (1/2) x * (if P then sgn x else 1) else 0

private theorem site_avg (ρ : ℝ) (P : Prop) [Decidable P] (a : Bool) :
    bm (1/2) a * (if P then ρ * xi (1/2) a else 1) =
      ∑ r : Option Bool, ∑ x : Bool, site ρ P a r x := by
  have root : Real.sqrt ((1:ℝ)/2*(1-1/2)) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  by_cases h : P <;> cases a <;>
    simp only [Fintype.sum_option, Fintype.sum_bool, site, xi, root, rm, star, bm,
      bit, sgn, h, ↓reduceIte] <;> norm_num <;> ring

private theorem extend_prod (S : Finset α) (f : α → ℝ) :
    (∏ i, if i ∈ S then f i else 1) = ∏ i ∈ S, f i := by
  rw [← prod_subset (subset_univ S) (fun i _ h => if_neg h)]
  exact prod_congr rfl fun i hi => if_pos hi

private theorem evaluate_site (ρ : ℝ) (f : Bits α → ℝ) (S : Finset α)
    (r : Res α) (x : Bits α) :
    (∑ a : Bits α, f a * ∏ i, site ρ (i ∈ S) (a i) (r i) (x i)) =
      rlaw ρ fair r * (law fair x * (f (fill r x) * ∏ i ∈ S, sgn (x i))) := by
  have h (a : Bits α) : (∀ i, (r i).getD (x i) = a i) ↔ fill r x = a :=
    funext_iff.symm
  simp only [site, Fintype.prod_ite_zero, h, prod_mul_distrib,
    extend_prod S (fun i => sgn (x i)), rlaw, law, fair]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

/-- First moment of a restricted coefficient, with inactive coordinates
included in the Walsh transform as dummy bits. -/
theorem restriction_mean (ρ : ℝ) (f : Bits α → ℝ) (S : Finset α) :
    ρ^S.card * fc (law fair) fair f S =
      ∑ r : Res α, rlaw ρ fair r * walsh (fun x => f (fill r x)) S := by
  calc
    _ = ∑ a : Bits α, f a * ∏ i, bm (1/2) (a i) *
        (if i ∈ S then ρ * xi (1/2) (a i) else 1) := by
      unfold fc
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [prod_mul_distrib, extend_prod S (fun i => ρ * xi (1/2) (a i)),
        prod_mul_distrib, prod_const]
      unfold law char fair
      ring
    _ = ∑ r : Res α, ∑ x : Bits α, ∑ a : Bits α,
        f a * ∏ i, site ρ (i ∈ S) (a i) (r i) (x i) := by
      simp_rw [site_avg, Fintype.prod_sum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [evaluate_site, walsh, mul_sum]
      rfl

theorem envelope_bound (R : Rules α m w) (hw : 1 ≤ w) (D : ℕ)
    (htree : (∑ r : Res α, rlaw (1/(128*(w:ℝ))) fair r *
      ∑ S : Finset α, ∑ j : Fin m,
        |walsh (fun x => if R.win (fill r x) = j then 1 else 0) S|) ≤ 2) :
    (∑ S : Finset α, if S.card ≤ D then envelope R S else 0) ≤ 2 * (128*(w:ℝ))^D := by
  let ρ := 1/(128*(w:ℝ))
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hp : 0 < ρ := by unfold ρ; positivity
  have hle : ρ ≤ 1 := (div_le_iff₀ (by linarith : 0 < 128*(w:ℝ))).mpr (by linarith)
  have hn := rlaw_nonneg (α := α) hw fair (by intro i; norm_num [fair])
  apply le_of_mul_le_mul_left _ (pow_pos hp D)
  have scale : ρ^D * (2 * (128*(w:ℝ))^D) = 2 := by
    rw [mul_left_comm, ← mul_pow, show ρ * (128*(w:ℝ)) = 1 by
      unfold ρ; exact div_mul_cancel₀ _ (by linarith), one_pow, mul_one]
  rw [scale]
  refine le_trans ?_ htree
  rw [mul_sum]
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  apply sum_le_sum
  intro S _
  split
  next hs =>
    unfold envelope
    rw [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro j _
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp.le hle hs) (abs_nonneg _)) ?_
    rw [← abs_of_nonneg (pow_pos hp S.card).le, ← abs_mul, restriction_mean]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro r _
    rw [abs_mul, abs_of_nonneg (hn r)]
  next =>
    rw [mul_zero]
    exact sum_nonneg fun r _ => sum_nonneg fun _ _ => mul_nonneg (hn r) (abs_nonneg _)

theorem envelope_label (R : Rules α m w) (b : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1)
    (S : Finset α) :
    |fc (law fair) fair (fun x => b (R.win x)) S| ≤ envelope R S := by
  have he : fc (law fair) fair (fun x => b (R.win x)) S =
      ∑ j : Fin m, b j * fc (law fair) fair (fun x => if R.win x = j then 1 else 0) S := by
    simp only [fc, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb j)

#print axioms restriction_mean
#print axioms envelope_bound
#print axioms envelope_label

end
end DL
