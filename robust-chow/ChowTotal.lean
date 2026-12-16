import ChowLowerTarget

/-! The sum of the cardinalities of all words by complement symmetry. -/
namespace Chow.Lower
open Finset

private theorem twice_total (k : ℕ) :
    2 * (∑ S : Word k, S.card) = k * 2^k := by
  let e : Word k ≃ Word k := ⟨compl,compl,compl_compl,compl_compl⟩
  have he : (∑ S : Word k, (Sᶜ : Word k).card) = ∑ S : Word k, S.card :=
    e.sum_comp card
  calc
    _ = ∑ S : Word k, (S.card + (Sᶜ : Word k).card) := by
      rw [sum_add_distrib,he,two_mul]
    _ = ∑ _S : Word k, k := by
      apply sum_congr rfl
      intro S _
      rw [card_add_card_compl,Fintype.card_fin]
    _ = _ := by simp [Word,mul_comm]

/-- At the final word every summand is included. Truncating two units per word
loses at most twice the number of words. -/
theorem total : Total := by
  intro k hk
  refine ⟨univ,?_,?_⟩
  · by_cases h : 2 ≤ k
    · exact Or.inl (by simpa using h)
    · have h1 : k = 1 := by omega
      subst k
      exact Or.inr (by simp [rank])
  · have h : (∑ S : Word k, S.card) ≤ bank (univ : Word k) + 2 * 2^k := by
      have count : (2:ℕ) * 2^k = ∑ _S : Word k, 2 := by simp [Word,mul_comm]
      rw [count,bank,← sum_add_distrib]
      apply sum_le_sum
      intro S _
      have hr : rank S ≤ rank (univ : Word k) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
      rw [if_pos hr]
      omega
    rw [← twice_total]
    omega

#print axioms total

end Chow.Lower
