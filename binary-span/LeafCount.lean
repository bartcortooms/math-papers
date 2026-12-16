import Dyadic

/-!
The rank factor of a directed leaf. Weight each set by 4096 to the
size of its complement and sum over the full Boolean lattice.
-/
namespace SharpSpan.Dyadic
open Finset
noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {t : ℕ}

set_option exponentiation.threshold 4096 in
private theorem level_ratio : (4097 : ℕ)^4096 ≤ 4 * 4096^4096 := by decide

theorem capped_card {k : ℕ} (hm : Fintype.card α = 4096*t)
    (F : Finset (Finset α)) (ht : ∀ s ∈ F, s.card ≤ k) :
    F.card ≤ 4096^k * 4^t := by
  let U := (univ : Finset α)
  have size : U.card = 4096*t := card_univ.trans hm
  have total : (4097:ℕ)^(4096*t) = ∑ s ∈ U.powerset, (4096:ℕ)^(U \ s).card := by
    have h := prod_add (fun _ : α => (1:ℕ)) (fun _ => 4096) U
    simp only [prod_const_one, one_mul, prod_const, size, show 1+4096 = (4097:ℕ) from rfl] at h
    exact h
  have sub : F ⊆ U.powerset := fun s _ => mem_powerset.mpr (subset_univ s)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (4096:ℕ)^(4096*t) by positivity)
  calc
    _ = ∑ _s ∈ F, (4096:ℕ)^(4096*t) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ F, 4096^k * 4096^(U \ s).card := by
      apply sum_le_sum
      intro s hs
      have h := card_sdiff_add_card_eq_card (show s ⊆ U from subset_univ s)
      rw [size, add_comm] at h
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide)
        (h.symm.le.trans (Nat.add_le_add (ht s hs) le_rfl))
    _ ≤ ∑ s ∈ U.powerset, 4096^k * 4096^(U \ s).card :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = 4096^k * 4097^(4096*t) := by rw [← mul_sum, total]
    _ ≤ 4096^k * (4 * 4096^4096)^t := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left level_ratio _)
    _ = 4096^k * 4^t * 4096^(4096*t) := by
      rw [mul_pow, ← mul_assoc, pow_mul 4096 4096 t]

theorem leaf_count (hm : Fintype.card α = 4096*t)
    (F : Finset (Finset α)) (ht : ∀ s ∈ F, s.card = t) :
    (∑ s : ↥F, ((1/15:ℝ)^s.val.card)^8) ≤ ((1/2:ℝ)^t)^16 := by
  have count : (F.card : ℝ) ≤ (16384:ℝ)^t := by
    have h := capped_card hm F (fun s hs => (ht s hs).le)
    rw [← mul_pow, show 4096 * 4 = (16384:ℕ) from rfl] at h
    exact_mod_cast h
  calc
    _ = (F.card:ℝ) * ((1/15:ℝ)^t)^8 := by
      simp only [show ∀ s : ↥F, s.val.card = t from fun s => ht _ s.property,
        sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (16384:ℝ)^t * ((1/15:ℝ)^t)^8 :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, mul_comm t 8, pow_mul, ← mul_pow,
        ← pow_mul _ t 16, mul_comm t 16, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

#print axioms leaf_count

end
end SharpSpan.Dyadic
