import QHeadTarget
import ChowAffine
import ChowSlab

/-! Resampling one side of a cut leaves an affine score on the other side. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

namespace CopiesProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def mix (m x y : Cube ι) : Cube ι :=
  fun i => if m i then x i else y i

private theorem mixed_avg (m : Cube ι) (f : Cube ι → ℝ) :
    avg (fun y => avg fun x => f (mix m x y)) = avg f := by
  let e : Cube ι × Cube ι → Cube ι × Cube ι :=
    fun z => (mix m z.1 z.2, mix m z.2 z.1)
  have he : Function.Involutive e := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> cases h : m i <;> simp [e, mix, h]
  have h := he.bijective.sum_comp (fun z => f z.2)
  simp only [Fintype.sum_prod_type, e] at h
  unfold avg
  rw [← sum_div, h, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

private theorem avg_square (f : Cube ι → ℝ) :
    (avg f)^2 ≤ avg fun x => (f x)^2 := by
  have h := SlabProof.cauchy f (fun _ => 1)
  have ht : avg (fun _ : Cube ι => (1:ℝ)^2) = 1 := by
    rw [avg, sum_const, card_univ, nsmul_eq_mul, one_pow, mul_one, div_self (by positivity)]
  simpa only [ht, mul_one] using h

private theorem pairs_mass (f : Cube ι → Cube ι → ℝ) :
    (Fintype.card (Cube ι):ℝ)^2 * (avg fun y => avg fun x => f x y)^2 ≤
      ∑ z : Cube ι × Cube ι, avg fun y => f z.1 y * f z.2 y := by
  apply (mul_le_mul_of_nonneg_left (avg_square (fun y => avg fun x => f x y))
    (sq_nonneg (Fintype.card (Cube ι):ℝ))).trans
  unfold avg
  rw [← sum_div, sum_comm (s := (univ : Finset (Cube ι × Cube ι))), ← mul_div_assoc, mul_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [div_pow, mul_div_cancel₀ _ (by positivity), Fintype.sum_prod_type, sq, sum_mul]
  simp only [mul_sum]

private theorem many_pairs (P : Cube ι → Prop) (m : Cube ι) (L : ℕ) (hL : 1000 ≤ L)
    (hp : err L ≤ prob P) :
    ∃ G : Finset (Cube ι × Cube ι),
      (Fintype.card (Cube ι):ℝ)^2 ≤ (2:ℝ)^(100*L) * G.card ∧
      ∀ z ∈ G, err (2*L+1) ≤ prob (fun y => P (mix m z.1 y) ∧ P (mix m z.2 y)) := by
  let f (x : Cube ι) : ℝ := if P x then 1 else 0
  let h (z : Cube ι × Cube ι) := avg fun y => f (mix m z.1 y) * f (mix m z.2 y)
  let G := univ.filter (fun z => err (2*L+1) ≤ h z)
  refine ⟨G, ?_, ?_⟩
  · have hδ : err L ^ 2 = 2 * err (2*L+1) := by
      rw [err, err, div_pow, one_pow, ← pow_mul, Nat.mul_comm L 2, pow_succ]
      field_simp
    have hlow : (Fintype.card (Cube ι):ℝ)^2 * (err L)^2 ≤ ∑ z, h z := by
      have hh := pairs_mass (fun x y => f (mix m x y))
      rw [mixed_avg] at hh
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold err; positivity) hp 2)
        (sq_nonneg _)).trans hh
    have hupper : ∑ z, h z ≤ ∑ z : Cube ι × Cube ι,
        (err (2*L+1) + if err (2*L+1) ≤ h z then 1 else 0) := by
      refine sum_le_sum fun z _ => ?_
      split
      · have hb : h z ≤ 1 := by
          unfold h avg
          rw [div_le_iff₀ (by positivity), one_mul]
          calc
            _ ≤ ∑ _y : Cube ι, (1:ℝ) := by
              apply sum_le_sum
              intro y _
              unfold f
              split_ifs <;> norm_num
            _ = _ := by simp
        exact hb.trans (le_add_of_nonneg_left (by unfold err; positivity))
      · rename_i hn
        exact (not_le.mp hn).le.trans (le_add_of_nonneg_right le_rfl)
    rw [sum_add_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul, ← sq, sum_const, nsmul_eq_mul, mul_one] at hupper
    rw [hδ] at hlow
    have hcard : (Fintype.card (Cube ι):ℝ)^2 * err (2*L+1) ≤ G.card := by
      unfold G
      linarith only [hlow, hupper]
    rw [err, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm] at hcard
    exact hcard.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  · intro z hz
    apply (mem_filter.mp hz).2.trans
    unfold h prob avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun y _ => ?_
    unfold f
    by_cases h₁ : P (mix m z.1 y) <;> by_cases h₂ : P (mix m z.2 y) <;> simp [h₁,h₂]

omit [DecidableEq ι] in
private theorem affine_difference (c : ℝ) (a : ι → ℝ) (M : ι → ι → ℝ)
    (hM : valid M) (m : Cube ι) (z : Cube ι × Cube ι) :
    ∃ t : ℝ, ∀ y, score c a M (mix m z.1 y) - score c a M (mix m z.2 y) =
      t + lin (crossing (onCut M m) z) y := by
  let D (i : ι) := if m i then a i * (bit (z.1 i) - bit (z.2 i)) else 0
  let E (i j : ι) := if m i = true ∧ m j = true then
    M i j * (bit (z.1 i) * bit (z.1 j) - bit (z.2 i) * bit (z.2 j)) else 0
  refine ⟨(∑ i, D i) + (∑ i, ∑ j, E i j)/2, fun y => ?_⟩
  have hd : lin a (mix m z.1 y) - lin a (mix m z.2 y) = ∑ i, D i := by
    rw [lin, lin, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases h : m i <;> simp [D, mix, h, mul_sub]
  let F (i j : ι) :=
    onCut M m i j * (bit (z.1 i) - bit (z.2 i)) * bit (y j)
  have hf : lin (crossing (onCut M m) z) y = ∑ i, ∑ j, F i j := by
    simp only [lin, crossing, sum_mul, F]
    exact sum_comm
  have he : quad M (mix m z.1 y) - quad M (mix m z.2 y) =
      ((∑ i, ∑ j, E i j) + (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F i j))/2 := by
    have hpoint (i j : ι) :
        M i j * bit (mix m z.1 y i) * bit (mix m z.1 y j) -
        M i j * bit (mix m z.2 y i) * bit (mix m z.2 y j) = E i j + F i j + F j i := by
      cases hi : m i <;> cases hj : m j <;>
        simp [E, F, mix, onCut, hi, hj, hM.2 j i] <;> ring
    rw [quad, quad, ← sub_div, ← sum_sub_distrib]
    simp only [← sum_sub_distrib, hpoint, sum_add_distrib]
    rw [sum_comm (f := fun i j => F j i)]
  rw [score, score, hf]
  linarith only [hd, he]

private theorem linear_bound (a : ι → ℝ) (t : ℝ) (L : ℕ) (hL : 1000 ≤ L)
    (hp : err (2*L+1) ≤ prob (fun y => |t + lin a y| ≤ 2)) :
    ∑ i, min ((a i)^2) 1 ≤ (2:ℝ)^(100*L) := by
  let b := fun i => a i / 2
  have hh : err (2*L+1) ≤
      prob (fun y => |lin (Affine.weights b (-t/2)) y| ≤ 1) := by
    apply hp.trans
    apply le_of_eq
    unfold prob
    rw [← Affine.avg_project (ι := ι) (fun y => if |t + lin a y| ≤ 2 then 1 else 0)]
    congr 1
    funext y
    dsimp only
    rw [Affine.lin_weights, abs_mul, show |bit (y none)| = 1 by
        cases y none <;> simp [bit, zi], one_mul]
    have hb : lin b (Affine.project y) = lin a (Affine.project y)/2 := by
      simp only [lin, b, div_mul_eq_mul_div, ← sum_div]
    rw [hb]
    have hi : |lin a (Affine.project y)/2 - -t/2| ≤ 1 ↔ |t + lin a (Affine.project y)| ≤ 2 := by
      rw [abs_le, abs_le]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [hi]
  have h := anti _ (Affine.weights b (-t/2)) (2*L+1) (by omega) hh
  rw [Fintype.sum_option] at h
  simp only [Affine.weights] at h
  calc
    _ ≤ 4 * (∑ i, min ((b i)^2) 1) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      unfold b
      rcases le_total ((a i/2)^2) 1 with hle | hge
      · rw [min_eq_left hle]
        apply (min_le_left _ _).trans
        exact le_of_eq (by ring)
      · rw [min_eq_right hge]
        exact (min_le_right _ _).trans (by norm_num)
    _ ≤ 4 * (2:ℝ)^(20*(2*L+1)) := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (le_min (sq_nonneg _) zero_le_one)).trans h) (by norm_num)
    _ ≤ _ := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem copies : TwoCopies := by
  intro ι _ _ c a M L hL hM hp m
  obtain ⟨G,hG,hpG⟩ := many_pairs _ m L hL hp
  refine ⟨G, by push_cast; exact hG, ?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := affine_difference c a M hM m z
  push_cast
  apply linear_bound _ t L hL
  apply (hpG z hz).trans
  unfold prob avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun y _ => ?_
  dsimp only
  split
  · rename_i hy
    obtain ⟨h₁,h₂⟩ := hy
    rw [← ht, if_pos]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · split <;> norm_num

end CopiesProof
end
end Chow.Q
