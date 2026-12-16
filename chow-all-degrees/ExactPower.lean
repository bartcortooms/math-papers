import ExactTarget
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max

/-! Expand each multiplicity into distinct row indices. Normalizing at
the smallest positive score gives a row attaining unit margin. -/
namespace Chow.Exact
noncomputable section
open Finset
open scoped Classical

theorem power_block : Chow.Lower.Obstruction → PowerBlock := by
  intro obs k
  by_cases hk : k = 0
  · subst k
    refine ⟨1, le_rfl, ?_, by decide⟩
    refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => 1,
      fun _ _ => true, by simp, by simp, ?_⟩
    simp [positiveRows, lin, bit, zi]
  obtain ⟨a,c,y,hc,hy,hsize⟩ := obs k (by omega)
  refine ⟨∑ x, c x, ?_, ?_, hsize⟩
  · by_contra! h
    have hz : ∑ x, c x = 0 := by omega
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hsize
    exact (not_lt_of_ge hsize) (pow_pos (by decide) _)
  · refine ⟨Lower.Addr k, (Σ x, Fin (c x)), inferInstance, inferInstance, a, fun i => i.1,
      by simp [Lower.Addr, Cube], by simp, ?_⟩
    constructor
    · exact fun i => hc.1 i.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt i.2.isLt))
    · intro j
      rw [Fintype.sum_sigma]
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc.2 j] using hy j

theorem minimize : Minimize := by
  intro ι α _ _ a x hn hx
  have hne : (univ : Finset α).Nonempty := card_pos.mp (by rw [card_univ]; exact hn)
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => lin a (x i)) hne
  let h := fun k => a k / lin a (x j)
  have he (i) : lin h (x i) = lin a (x i) / lin a (x j) := by
    simp only [lin,h,sum_div,div_mul_eq_mul_div]
  refine ⟨h,j,fun i => ?_,?_⟩
  · rw [he, le_div_iff₀ (hx.1 j),one_mul]
    exact hj i (mem_univ i)
  · rw [he,div_self (hx.1 j).ne']

#print axioms power_block
#print axioms minimize
end
end Chow.Exact
