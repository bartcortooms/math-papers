import ExpectedWitness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Convert the zero-bias hypothesis of main.md to the exact marginal
hypothesis of Witness. Only the nonempty moments are needed. -/
namespace Review
noncomputable section
open Finset Witness
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem match_of_zero_bias (P : Fn ι) (q : ℕ) (total : (∑ x, P x) = 1)
    (hz : ∀ A : Finset ι, A.Nonempty → A.card ≤ q → (∑ x, P x * chi A x) = 0) :
    Match P q := by
  intro S hs v
  have one (x : Bits ι) :
      (if ∀ j ∈ S, x j = v j then P x else 0) =
        (1/2 : ℝ)^S.card * (∑ A ∈ S.powerset, chi A v * (P x * chi A x)) := by
    have product : (∑ A ∈ S.powerset, chi A v * (P x * chi A x)) =
        P x * ∏ j ∈ S, (1 + sign (v j) * sign (x j)) := by
      rw [prod_one_add, mul_sum]
      apply sum_congr rfl
      intro A _
      rw [prod_mul_distrib]
      exact mul_left_comm _ _ _
    rw [product, mul_left_comm, ← prod_const, ← prod_mul_distrib]
    split
    next h =>
      rw [prod_eq_one, mul_one]
      intro j hj
      rw [h j hj]
      cases v j <;> norm_num [sign]
    next h =>
      obtain ⟨j,hj⟩ := not_forall.mp h
      obtain ⟨hj,hne⟩ := Classical.not_imp.mp hj
      rw [prod_eq_zero hj, mul_zero]
      cases hv : v j <;> cases hx : x j <;> simp [hv, hx, sign] at hne ⊢
  simp_rw [one]
  rw [← mul_sum, sum_comm, sum_eq_single (∅ : Finset ι)]
  · simp [chi, total]
  · intro A hA hn
    rw [← mul_sum, hz A (nonempty_iff_ne_empty.mpr hn)
      ((card_le_card (mem_powerset.mp hA)).trans hs), mul_zero]
  · simp

#print axioms match_of_zero_bias

end
end Review
