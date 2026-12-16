import TransferDefs
import ReviewSelection
import Commute
import WFourier

/-!
The commutator at each input. Fourier inversion expands the low-degree
factor under an arbitrary signed law T. Toggling each support by U is a
bijection and permits truncation at 2k+W before the mixed differences.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [DecidableEq ι]

private def toggle (S U : Finset ι) := (S ∪ U) \ (S ∩ U)

private theorem toggle_twice (S U : Finset ι) : toggle (toggle S U) U = S := by
  ext i
  by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;> simp [toggle, hs, hu]

private theorem toggle_bound (S U : Finset ι) :
    S.card ≤ (toggle S U).card + U.card := by
  calc
    _ = (toggle (toggle S U) U).card := by rw [toggle_twice]
    _ ≤ _ := (card_le_card sdiff_subset).trans (card_union_le _ _)

variable [Fintype ι]

private theorem chi_toggle (S U : Finset ι) (x : Bits ι) :
    chi (toggle S U) x = chi S x * chi U x := by
  have extend (A : Finset ι) : chi A x = ∏ i, if i ∈ A then sign (x i) else 1 := by
    rw [← prod_subset (subset_univ A) (fun i _ h => by simp [h])]
    exact prod_congr rfl fun i hi => by simp [hi]
  rw [extend, extend, extend, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases hu : i ∈ U <;>
    cases hx : x i <;> norm_num [toggle, hs, hu, sign, hx]

private theorem corr_product (T g p : Fn ι) (S : Finset ι) :
    corr T (fun y => p y * g y) S = ∑ U, hat p U * corr T g (toggle S U) := by
  unfold corr
  simp only [← inversion p, chi_toggle, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  exact sum_congr rfl fun y _ => by ring

private theorem K_product (φ : ℤ → ℝ) (T g p : Fn ι) (x : Bits ι) :
    K φ T (fun y => p y * g y) x =
      ∑ S, corr T g S * chi S x * ∑ U, hat p U * chi U x * φ (toggle S U).card := by
  simp only [K, corr_product, mul_sum, sum_mul]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro U _
  symm
  refine sum_bij' (fun S _ => toggle S U) (fun S _ => toggle S U)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun S _ => toggle_twice S U) (fun S _ => toggle_twice S U) ?_
  intro S _
  dsimp only
  rw [toggle_twice, chi_toggle]
  ring

variable {W k : ℕ} {φ : ℤ → ℝ}

private theorem clipped_difference (hs : Smooth W k φ) (T g p : Fn ι) (hp : low p W)
    (x : Bits ι) :
    K φ T (fun y => p y * g y) x - p x * K φ T g x =
      ∑ S, coeff T g (2*k+W) S * chi S x *
        ∑ U, hat p U * chi U x * (φ (toggle S U).card - φ S.card) := by
  rw [K_product, K, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : S.card ≤ 2*k+W
  · rw [coeff, if_pos h]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul (f := fun U => hat p U * chi U x)
      (a := φ S.card), inversion]
    ring
  · have zero : ∑ U, hat p U * chi U x * φ (toggle S U).card = 0 := by
      apply sum_eq_zero
      intro U _
      by_cases hu : W < U.card
      · rw [hp U hu, zero_mul, zero_mul]
      · have := toggle_bound S U
        rw [hs.vanish _ (by omega), mul_zero]
    rw [zero, coeff, if_neg h, hs.vanish S.card (by omega)]
    ring

omit [DecidableEq ι] in
private theorem by_order (z : Finset ι → ℕ → ℝ)
    (hz : ∀ A b, W < A.card → z A b = 0) :
    (∑ A, ∑ b ∈ range (W+1), if 0 < A.card+b then z A b else 0) =
      ∑ a ∈ range (W+1), ∑ b ∈ range (W+1),
        if 0 < a+b then ∑ A, if A.card = a then z A b else 0 else 0 := by
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  trans ∑ A, ∑ a ∈ range (W+1), if 0 < a+b then
    (if A.card = a then z A b else 0) else 0
  · apply sum_congr rfl
    intro A _
    by_cases h : W < A.card
    · simp [hz A b h]
    · rw [sum_eq_single_of_mem A.card (mem_range.mpr (by omega))]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases h : 0 < a+b <;> simp [h]

private theorem point_expand (hs : Smooth W k φ) (T g p : Fn ι) (hp : low p W)
    (x : Bits ι) :
    K φ T (fun y => p y * g y) x - p x * K φ T g x =
      ∑ a ∈ range (W+1), ∑ b ∈ range (W+1), if 0 < a+b then
        ∑ A, if A.card = a then marked p A b x * Y φ (coeff T g (2*k+W)) b A x
              else 0 else 0 := by
  rw [clipped_difference hs T g p hp x]
  unfold toggle
  rw [PathShift.grouped φ W (fun U => hat p U * chi U x)
    (fun S => coeff T g (2*k+W) S * chi S x) (fun U hu => by simp [hp U hu])]
  let z (A : Finset ι) (b : ℕ) := marked p A b x * Y φ (coeff T g (2*k+W)) b A x
  have hz (A : Finset ι) (b : ℕ) (h : W < A.card) : z A b = 0 := by
    have m : marked p A b x = 0 := by
      apply sum_eq_zero
      intro U _
      by_cases sub : A ⊆ U
      · simp [hp U (h.trans_le (card_le_card sub))]
      · simp [sub]
    simp [z, m]
  refine Eq.trans ?_ (by_order z hz)
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro b _
  by_cases h : 0 < A.card+b
  · simp only [h, and_true, if_true]
    rfl
  · simp [h]

private theorem exchange {X : Type} [Fintype I] [Fintype X] (B : Finset ℕ)
    (z : I → X → ℕ → ℕ → ℝ) :
    (∑ i, ∑ x, ∑ a ∈ B, ∑ b ∈ B, z i x a b) =
      ∑ a ∈ B, ∑ b ∈ B, ∑ i, ∑ x, z i x a b := by
  have inner (i : I) : (∑ x, ∑ a ∈ B, ∑ b ∈ B, z i x a b) =
      ∑ a ∈ B, ∑ b ∈ B, ∑ x, z i x a b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [inner]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype I]

/-- Exact expansion for both orientations of the comparison. Neither law
needs matching, and the selector need not be disjoint for this identity. -/
theorem expand_comm (hs : Smooth W k φ) (R T g : Fn ι) (pick p : I → Fn ι)
    (hp : ∀ i, low (p i) W) :
    comm φ R T g pick p =
      ∑ a ∈ range (W+1), ∑ b ∈ range (W+1),
        if 0 < a+b then Review.contraction R pick p (Y φ (coeff T g (2*k+W)) b) a b
        else 0 := by
  unfold comm
  simp_rw [fun i => point_expand hs T g (p i) (hp i), mul_sum]
  rw [exchange]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : 0 < a+b <;> simp [h, Review.contraction]

#print axioms expand_comm

end
end CircuitTransfer
