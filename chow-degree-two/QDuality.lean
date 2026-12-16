import QFinalTarget

/-! Only the moments through degree two contribute to a quadratic test. -/
namespace Chow.Q
noncomputable section
open Finset

namespace DualityProof
variable {ι : Type}

private def chi (S : Finset ι) (x : Cube ι) : ℝ := ∏ j ∈ S, bit (x j)

private theorem basic [DecidableEq ι] (i j : Option ι) :
    ∃ S : Finset ι, S.card ≤ 2 ∧ (fun x : Cube ι => coord x i * coord x j) = chi S := by
  cases i with
  | none =>
    cases j with
    | none => exact ⟨∅, by simp, funext fun _ => by simp [coord, chi]⟩
    | some j => exact ⟨{j}, by simp, funext fun _ => by simp [coord, chi]⟩
  | some i =>
    cases j with
    | none => exact ⟨{i}, by simp, funext fun _ => by simp [coord, chi]⟩
    | some j =>
      by_cases h : i = j
      · subst j
        refine ⟨∅, by simp, ?_⟩
        funext x
        cases hx : x i <;> simp [coord, chi, bit, zi, hx]
      · exact ⟨{i,j}, by simp [h], funext fun _ => by simp [coord, chi, h]⟩

variable [Fintype ι] [DecidableEq ι]

private def moment (D : Cube ι → ℝ) (S : Finset ι) : ℝ :=
  avg (fun x => D x * chi S x)

private theorem orthogonal (S T : Finset ι) :
    moment (chi S) T = if S = T then 1 else 0 := by
  let u (A : Finset ι) (i : ι) (b : Bool) := if i ∈ A then bit b else 1
  have extend (A : Finset ι) (x : Cube ι) : chi A x = ∏ i, u A i (x i) := by
    rw [← prod_subset (subset_univ A) (fun i _ hi => by simp [u, hi])]
    exact prod_congr rfl fun i hi => by simp [u, hi]
  have hsum : (∑ x : Cube ι, chi S x * chi T x) =
      ∏ i, ∑ b : Bool, u S i b * u T i b := by
    rw [Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => u S i b * u T i b)]
    exact sum_congr rfl fun x _ => by rw [extend, extend, prod_mul_distrib]
  rw [moment, avg, hsum]
  by_cases he : S = T
  · subst T
    have htwo (i : ι) : (∑ b : Bool, u S i b * u S i b) = 2 := by
      by_cases hi : i ∈ S <;> norm_num [Fintype.sum_bool, u, hi, bit, zi]
    rw [if_pos rfl]
    simp only [htwo, prod_const, card_univ]
    have hn : (Fintype.card (Cube ι):ℝ) = 2^Fintype.card ι := by simp [Cube]
    rw [hn, div_self (by positivity)]
  · have diff : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! h
      exact he (Finset.ext h)
    obtain ⟨i, hi⟩ := diff
    have hz : (∑ b : Bool, u S i b * u T i b) = 0 := by
      by_cases hs : i ∈ S
      · have ht : i ∉ T := fun ht => hi (iff_of_true hs ht)
        simp [u, bit, zi, hs, ht]
      · have ht : i ∈ T := by
          by_contra hn
          exact hi (iff_of_false hs hn)
        simp [u, bit, zi, hs, ht]
    rw [prod_eq_zero (mem_univ i) hz, zero_div, if_neg he]

private def low (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Finset ι) :=
  univ.filter fun S : Finset ι => S.card ≤ 2

/-- The projection formula for a quadratic test, including repeated variables
and constant terms. -/
private theorem pair (D T : Cube ι → ℝ) (hT : Poly T) :
    avg (fun x => D x * T x) = ∑ S ∈ low ι, moment D S * moment T S := by
  induction hT with
  | basic i j =>
    obtain ⟨S, hs, h⟩ := basic i j
    rw [h]
    have hm : S ∈ low ι := mem_filter.mpr ⟨mem_univ _, hs⟩
    change moment D S = _
    simp [orthogonal, hm]
  | add hp hq ihp ihq =>
    simp only [moment, avg, add_mul, mul_add, sum_add_distrib, add_div] at ihp ihq ⊢
    rw [ihp, ihq]
  | @scale a p hp ih =>
    have hm (S : Finset ι) : moment (fun x => a * p x) S = a * moment p S := by
      simp only [moment, avg, mul_assoc, ← mul_sum, mul_div_assoc]
    have h : avg (fun x => D x * (a * p x)) = a * avg (fun x => D x * p x) := by
      simp only [avg, mul_left_comm (D _) a, ← mul_sum, mul_div_assoc]
    rw [h, ih, mul_sum]
    exact sum_congr rfl fun S _ => by rw [hm, mul_left_comm]

private theorem square (D : Cube ι → ℝ) :
    params D = ∑ S ∈ low ι, (moment D S)^2 := by
  rw [low, sum_filter]
  rfl

end DualityProof

open DualityProof in
theorem duality : Duality := by
  intro ι _ _ D T hT
  have he : avg (fun x => (T x)^2) = ∑ S ∈ low ι, (moment T S)^2 := by
    simp only [sq]
    exact pair T T hT
  rw [pair D T hT, square, he]
  exact sum_mul_sq_le_sq_mul_sq _ (moment D) (moment T)

#print axioms duality

end
end Chow.Q
