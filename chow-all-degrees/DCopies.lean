import DTailTarget
import DPoly
import ChowSlab

/-! Take two independent copies on one side of a cut. A large family of pairs
has enough mass near zero for the preceding degree head bound to apply. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace CopiesProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem mixed_avg (m : Finset ι) (f : Cube ι → ℝ) :
    avg (fun y => avg fun x => f (mix m x y)) = avg f := by
  let e : Cube ι × Cube ι → Cube ι × Cube ι :=
    fun z => (mix m z.1 z.2, mix m z.2 z.1)
  have he : Function.Involutive e := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ m <;> simp [e, mix, h]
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

private theorem many_pairs (P : Cube ι → Prop) (m : Finset ι) (L : ℕ) (hL : 1000 ≤ L)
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

private theorem pair_small (p u : Cube ι → ℝ) :
    prob (fun y => |p y| ≤ 1 ∧ |u y| ≤ 1) ≤
    prob (fun y => |(1/2:ℝ) * (p y - u y)| ≤ 1) := by
  unfold prob avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun y _ => ?_
  dsimp only
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := h
    rw [if_pos]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · split <;> norm_num

private theorem top_mass (A : ι → Finset ι → ℝ) (z : Cube ι × Cube ι)
    (q : Cube ι → ℝ) (t : ℕ) (J : Finset ι)
    (h : ∀ S : Finset ι, diffCol A z S = if S.card = t then mom q S else 0) :
    (∑ S : Finset ι, if Disjoint S J then (diffCol A z S)^2 else 0) =
      4 * tailMass t J (fun y => (1/2:ℝ) * q y) := by
  rw [tailMass, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [h, mom_scale]
  by_cases hs : S.card = t <;> by_cases hd : Disjoint S J <;>
    simp [hs, hd]
  ring

private theorem bounds (t a L : ℕ) (hL : 1000 ≤ L) :
    let b := 100+3*a+t
    100*L ≤ b*L ∧ 2+a*(2*L+1) ≤ b*L ∧ t ≤ b*L := by
  intro b
  have ha : a ≤ a*L := Nat.le_mul_of_pos_right _ (by omega)
  have ht : t ≤ t*L := Nat.le_mul_of_pos_right _ (by omega)
  unfold b
  constructor
  · exact Nat.mul_le_mul_right L (by omega)
  constructor <;> nlinarith only [ha, ht, hL, Nat.zero_le (a*L), Nat.zero_le (t*L)]

end CopiesProof

open CopiesProof in
theorem copies : Difference → Copies := by
  intro diff t a _ head
  let b := 100+3*a+t
  refine ⟨b, le_rfl, ?_⟩
  intro ι _ _ L p hL hp hprob
  obtain ⟨hb₁,hb₂,hb₃⟩ := bounds t a L hL
  change 100*L ≤ b*L at hb₁
  change 2+a*(2*L+1) ≤ b*L at hb₂
  change t ≤ b*L at hb₃
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),
    hb₃.trans (Nat.lt_two_pow_self (n := b*L)).le, ?_⟩
  intro H
  obtain ⟨G,hG,hpG⟩ := many_pairs _ H L hL hprob
  let A := cut t H (mom p)
  have on_pair (z : Cube ι × Cube ι) (hz : z ∈ G) :
      ∃ J : Finset ι, J.card ≤ 2^(b*L) ∧
        (∑ S : Finset ι, if Disjoint S J then (diffCol A z S)^2 else 0) ≤
          (2:ℝ)^(b*L) := by
    let q := fun y => p (mix H z.1 y) - p (mix H z.2 y)
    obtain ⟨hq,hcol⟩ := diff ι t H p hp z
    have hsmall : err (2*L+1) ≤ prob (fun y => |(1/2:ℝ) * q y| ≤ 1) :=
      (hpG z hz).trans (pair_small (fun y => p (mix H z.1 y)) (fun y => p (mix H z.2 y)))
    obtain ⟨J,hc,hm⟩ := head ι (fun y => (1/2:ℝ) * q y) (2*L+1)
      (by omega) (hq.scale _) hsmall
    refine ⟨J, hc.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
    rw [top_mass A z q t J hcol]
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hb₂
  let J := fun z => if hz : z ∈ G then Classical.choose (on_pair z hz) else ∅
  refine ⟨G, J, ?_, ?_⟩
  · push_cast
    exact hG.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hb₁) (by positivity))
  · intro z hz
    dsimp only [J]
    rw [dif_pos hz]
    push_cast
    exact Classical.choose_spec (on_pair z hz)

#print axioms Chow.Deg.copies

end
end Chow.Deg
