import QHeadTarget
import ChowAnti
import Mathlib.Data.Real.Sqrt

/-! Apply the scalar small-ball theorem to the row coefficients and
their negatives. The two independent sign inputs form a single cube. -/
namespace Chow.Q.VectorProof
noncomputable section
open Finset
open scoped Classical

variable {ι : Type}

private def join : Cube ι × Cube ι ≃ Cube (ι ⊕ ι) where
  toFun z := Sum.elim z.1 z.2
  invFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

variable [Fintype ι]

def diff (b : ι → ℝ) (z : Cube ι × Cube ι) : ℝ :=
  ∑ i, b i * (bit (z.1 i) - bit (z.2 i))

private def scaled (b : ι → ℝ) (r : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => b i / r) (fun i => -(b i / r))

private lemma scaled_sum (b : ι → ℝ) (r : ℝ) (z : Cube ι × Cube ι) :
    lin (scaled b r) (join z) = diff b z / r := by
  rw [lin, Fintype.sum_sum_type]
  simp only [scaled, join, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, neg_mul,
    sum_neg_distrib, diff, mul_sub, sum_sub_distrib, sub_div, sum_div, div_mul_eq_mul_div]
  rw [sub_eq_add_neg]

variable [DecidableEq ι]

private lemma mass (b : ι → ℝ) (G : Finset (Cube ι × Cube ι)) (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (hr2 : r^2 = 12 * R)
    (hG : (Fintype.card (Cube ι):ℝ)^2 ≤ 2*R*G.card)
    (hH : (∑ z ∈ G, (diff b z)^2) ≤ 6 * (G.card * R)) :
    1 ≤ 4 * R * prob (fun x => |lin (scaled b r) x| ≤ 1) := by
  let f := fun y => if |lin (scaled b r) y| ≤ 1 then (1:ℝ) else 0
  have point (z : Cube ι × Cube ι) :
      12 * R ≤ (diff b z)^2 + (12 * R) * f (join z) := by
    unfold f
    split
    next =>
      rw [mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    next h =>
      rw [scaled_sum, abs_div, abs_of_pos hr, div_le_one hr] at h
      rw [mul_zero,add_zero,← hr2,← sq_abs (diff b z)]
      exact pow_le_pow_left₀ hr.le (le_of_not_ge h) 2
  have hs := sum_le_sum (s := G) (fun z _ => point z)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at hs
  have hmore : (∑ z ∈ G, f (join z)) ≤ ∑ y, f y := by
    rw [← join.sum_comp f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
      unfold f
      split <;> norm_num)
  have hc : (Fintype.card (Cube (ι ⊕ ι)):ℝ) = (Fintype.card (Cube ι):ℝ)^2 := by
    rw [← Fintype.card_congr (join (ι := ι)), Fintype.card_prod,Nat.cast_mul,sq]
  change 1 ≤ 4 * R * ((∑ y, f y) / (Fintype.card (Cube (ι ⊕ ι)):ℝ))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,hc]
  linarith only [hs,hH,hG,mul_le_mul_of_nonneg_left hmore hR.le]

private lemma scalar_energy (a : ι → ℝ) (R : ℝ)
    (hp : 1 ≤ 4 * R * prob (fun x => |lin a x| ≤ 1)) :
    (∑ i, min ((a i)^2) 1) ≤ (4*R)^2 * 16 := by
  let C := ∑ i, min ((a i)^2) 1
  have nn : 0 ≤ C := sum_nonneg fun _ _ => le_min (sq_nonneg _) zero_le_one
  have he := pow_le_pow_left₀ zero_le_one hp 2
  rw [one_pow,mul_pow] at he
  refine le_trans (le_mul_of_one_le_left nn he) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (AntiProof.small_ball a) (sq_nonneg _)

theorem scalar (b m : ι → ℝ) (G : Finset (Cube ι × Cube ι)) (R : ℝ)
    (hR : 0 < R) (hm : ∀ i, m i ≤ R)
    (hG : (Fintype.card (Cube ι):ℝ)^2 ≤ 2*R*G.card)
    (hH : (∑ z ∈ G, (diff b z)^2) ≤ 6 * (G.card * R)) :
    (∑ i, min ((b i)^2) (m i)) ≤ 3072 * R^3 := by
  let r := Real.sqrt (12 * R)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = 12 * R := Real.sq_sqrt (by positivity)
  have hs := scalar_energy (scaled b r) R (mass b G R r hR hr hr2 hG hH)
  rw [Fintype.sum_sum_type] at hs
  have upper : (∑ i, min ((b i/r)^2) 1) ≤ (4 * R)^2 * 16 :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_min (sq_nonneg _) zero_le_one)).trans hs
  calc
    _ ≤ r^2 * ∑ i, min ((b i/r)^2) 1 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_min_of_nonneg _ _ (sq_nonneg _),div_pow,mul_div_cancel₀ _ (by positivity),mul_one]
      exact min_le_min le_rfl (by rw [hr2]; linarith [hm i])
    _ ≤ r^2 * ((4 * R)^2 * 16) := mul_le_mul_of_nonneg_left upper (sq_nonneg _)
    _ = _ := by rw [hr2]; ring

#print axioms scalar
end
end Chow.Q.VectorProof
