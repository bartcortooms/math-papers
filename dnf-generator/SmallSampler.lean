import ExpectedSampler
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two-element small-bias sampler. For any nonempty selection of
positions the parity expectation equals the fraction of field elements
which are roots of the polynomial with those exponents. -/

namespace Sampler
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

private def supportPoly (K : Type) [Field K] (S : Finset (Fin n)) : K[X] :=
  ∑ i ∈ S, X ^ i.val

private theorem poly_ne (S : Finset (Fin n)) (hS : S.Nonempty) :
    supportPoly K S ≠ 0 := by
  obtain ⟨i,hi⟩ := hS
  have hc : (supportPoly K S).coeff i.val = 1 := by
    rw [supportPoly, finset_sum_coeff, sum_eq_single_of_mem i hi, coeff_X_pow_self]
    intro j _ hj
    exact (coeff_X_pow _ _).trans (if_neg (fun h => hj (Fin.ext h.symm)))
  intro he
  rw [he, coeff_zero] at hc
  exact zero_ne_one hc

private theorem poly_degree (S : Finset (Fin n)) :
    (supportPoly K S).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_X_pow]
  omega

private theorem sign_product (ψ : K → ℝ) (hz : ψ 0 = 1)
    (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) (u v : K) (S : Finset (Fin n)) :
    (∏ i ∈ S, ψ (v * u ^ i.val)) = ψ (v * (supportPoly K S).eval u) := by
  induction S using Finset.induction_on with
  | empty => simp [supportPoly, hz]
  | @insert i S hi ih =>
    have he : supportPoly K (insert i S) = X ^ i.val + supportPoly K S :=
      sum_insert hi
    rw [prod_insert hi, ih, he, eval_add, eval_pow, eval_X, mul_add, ha]

variable [Fintype K]

private theorem cancel (ψ : K → ℝ)
    (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) {a : K} (hn : ψ a = -1)
    {z : K} (h : z ≠ 0) : (∑ v : K, ψ (v * z)) = 0 := by
  have e : (∑ v : K, ψ ((a / z + v) * z)) = ∑ v : K, ψ (v * z) :=
    Equiv.sum_comp (Equiv.addLeft (a / z)) (fun v => ψ (v * z))
  simp only [add_mul, div_mul_cancel₀ _ h, ha, hn, neg_one_mul, sum_neg_distrib] at e
  linarith

/-- In fact the degree bound is n−1. No independence properties of the
output signs are assumed. -/
theorem field_bound (ψ : K → ℝ) (hz : ψ 0 = 1)
    (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) {a : K} (hn : ψ a = -1)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    |(∑ u : K, ∑ v : K, ∏ i ∈ S, ψ (v * u ^ i.val)) / (Fintype.card K : ℝ)^2|
      ≤ ((n-1 : ℕ) : ℝ) / Fintype.card K := by
  classical
  let Z := univ.filter (fun u : K => (supportPoly K S).eval u = 0)
  have bound : Z.card ≤ n-1 := by
    refine le_trans (card_le_degree_of_subset_roots ?_) (poly_degree (K := K) S)
    intro u hu
    exact (mem_roots (poly_ne S hS)).mpr ((mem_filter.mp hu).2)
  have row (u : K) :
      (∑ v : K, ∏ i ∈ S, ψ (v * u ^ i.val)) =
        if (supportPoly K S).eval u = 0 then (Fintype.card K : ℝ) else 0 := by
    simp_rw [sign_product ψ hz ha u]
    split
    next h => simp [h, hz]
    next h => exact cancel ψ ha hn h
  simp_rw [row]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change |(Z.card : ℝ) * (Fintype.card K : ℝ) / (Fintype.card K : ℝ)^2| ≤ _
  have hp : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [abs_of_nonneg (by positivity), sq, mul_div_mul_right _ _ hp.ne']
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) hp.le

theorem full_bias : FullBias := by
  intro K _ _ _ ψ ha hn
  obtain ⟨a,hs⟩ := hn
  have hz : ψ 0 = 1 := by rw [← CharTwo.add_self_eq_zero a, ha, hs]; simp
  constructor
  · intro x
    have he : ψ x ^ 2 = (1:ℝ)^2 := by rw [sq, ← ha, CharTwo.add_self_eq_zero, hz, one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  · intro n S hS
    exact (field_bound ψ hz ha hs S hS).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity))

#print axioms field_bound
#print axioms full_bias

end
end Sampler
