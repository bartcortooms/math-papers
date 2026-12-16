import LeafCount
import ProductSpread

/-!
Finite numerical estimates for the good restriction in the formula
theorem. The second estimate averages over all positive-side samples,
including the empty set.
-/
namespace SharpSpan.Dyadic
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {t : ℕ}

theorem small_sets (hm : Fintype.card α = 4096*t) :
    (((univ : Finset (Finset α)).filter fun s => s.card ≤ 2*t).card:ℝ) ≤
      (2:ℝ)^(32*t) := by
  let F := (univ : Finset (Finset α)).filter fun s => s.card ≤ 2*t
  have h : F.card ≤ 2^(32*t) := by
    refine (capped_card (k := 2*t) hm F (fun _ hs => (mem_filter.mp hs).2)).trans ?_
    rw [pow_mul, ← mul_pow, pow_mul 2 32 t]
    exact Nat.pow_le_pow_left (by decide) _
  change (F.card:ℝ) ≤ _
  exact_mod_cast h

private theorem half_power_mean :
    (∑ S : Finset α, weight (1/16) S * (1/2:ℝ)^S.card) =
      (31/32:ℝ)^(Fintype.card α) := by
  let f := fun (_ : α) (b : Bool) => if b then (1/2:ℝ) else 1
  have eval (S : Finset α) : (∏ i, f i (bit i S)) = (1/2:ℝ)^S.card := by
    rw [← prod_subset (subset_univ S) (fun i _ hi => by simp [f,bit,hi]), ← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,bit,hi]
  have avg (i : α) : (1-1/16)*f i false + 1/16*f i true = 31/32 := by
    norm_num [f]
  have law := weight_law (α := α) (1/16) (Fintype.card α) univ
    (by simp) f
  simpa only [eval,avg,prod_const,card_univ] using law

theorem positive_average (hm : Fintype.card α = 4096*t) :
    (∑ S : Finset α, weight (1/16) S * ((2:ℝ)^(128*t) / 2^S.card)) ≤
      (1/2:ℝ)^(32*t) := by
  have decay : (31/32:ℝ)^(Fintype.card α) ≤ (1/2:ℝ)^(160*t) := by
    calc
      _ ≤ (31/32:ℝ)^(25*(160*t)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ = (2:ℝ)^(128*t) * ∑ S : Finset α, weight (1/16) S * (1/2:ℝ)^S.card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      rw [div_pow,one_pow,mul_left_comm ((2:ℝ)^(128*t)),mul_one_div]
    _ ≤ (2:ℝ)^(128*t) * (1/2:ℝ)^(160*t) := by
      rw [half_power_mean]
      exact mul_le_mul_of_nonneg_left decay (by positivity)
    _ = _ := by
      rw [show 160*t = 128*t+32*t by omega, pow_add, ← mul_assoc, ← mul_pow]
      norm_num

#print axioms small_sets
#print axioms positive_average

end
end SharpSpan.Dyadic
