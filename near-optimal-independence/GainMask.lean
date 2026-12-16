import GainDefs

/-!
The commutator only sees frequencies at least k-W+1. To justify discarding
the others, reconstruct the full shift difference before grouping by the
two orders. Individual mixed differences need not vanish below this level.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [DecidableEq ι] [Fintype ι] {W k : ℕ} {φ : ℤ → ℝ}

private theorem orders_at (φ : ℤ → ℝ) (p : Fn ι) (hp : low p W)
    (c : Finset ι → ℝ) (x : Bits ι) :
    (∑ S, c S * chi S x * ∑ U, hat p U * chi U x *
      (φ ((S ∪ U) \ (S ∩ U)).card - φ S.card)) =
    ∑ a ∈ range (W+1), ∑ b ∈ range (W+1), if 0 < a+b then
      ∑ A, if A.card = a then marked p A b x * Y φ c b A x else 0 else 0 := by
  rw [PathShift.grouped φ W (fun U => hat p U * chi U x)
    (fun S => c S * chi S x) (fun U hu => by simp [hp U hu])]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  trans ∑ A, ∑ a ∈ range (W+1), if 0 < a+b then
    (if A.card = a then marked p A b x * Y φ c b A x else 0) else 0
  · apply sum_congr rfl
    intro A _
    change marked p A b x * _ = _
    by_cases large : W < A.card
    · have zero : marked p A b x = 0 := by
        apply sum_eq_zero
        intro U _
        by_cases sub : A ⊆ U
        · simp [hp U (large.trans_le (card_le_card sub))]
        · simp [sub]
      simp [zero]
    rw [sum_eq_single_of_mem A.card (mem_range.mpr (by omega))]
    · by_cases pos : 0 < A.card+b <;> simp [Y, pos]
    · intro a _ ha
      simp [Ne.symm ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases pos : 0 < a+b <;> simp [pos]

variable [Fintype I]

private theorem all_orders (φ : ℤ → ℝ) (R : Fn ι) (pick p : I → Fn ι)
    (hp : ∀ i, low (p i) W) (c : Finset ι → ℝ) :
    (∑ a ∈ range (W+1), ∑ b ∈ range (W+1),
      if 0 < a+b then Review.contraction R pick p (Y φ c b) a b else 0) =
    ∑ i, ∑ x, R x * pick i x * (∑ S, c S * chi S x * ∑ U, hat (p i) U * chi U x *
      (φ ((S ∪ U) \ (S ∩ U)).card - φ S.card)) := by
  simp_rw [fun i => orders_at φ (p i) (hp i) c, mul_sum]
  have swap {B : Type} [Fintype B] (z : B → ℕ → ℕ → ℝ) :
      (∑ i, ∑ a ∈ range (W+1), ∑ b ∈ range (W+1), z i a b) =
        ∑ a ∈ range (W+1), ∑ b ∈ range (W+1), ∑ i, z i a b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  conv_rhs =>
    enter [2, i]
    rw [swap]
  rw [swap]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : 0 < a+b <;> simp [h, Review.contraction]

/-- In both orientations one can truncate below k-W+1 before expanding. -/
theorem expand_high (hs : Smooth W k φ) (R T g : Fn ι) (pick p : I → Fn ι)
    (hp : ∀ i, low (p i) W) (hk : W ≤ k) :
    comm φ R T g pick p =
      ∑ a ∈ range (W+1), ∑ b ∈ range (W+1),
        if 0 < a+b then
          Review.contraction R pick p (Y φ (topCoeff T g (2*k+W) (k-W+1)) b) a b
        else 0 := by
  rw [expand_comm hs R T g pick p hp, all_orders φ R pick p hp, all_orders φ R pick p hp]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  rw [ReviewMask.cutoff_mask hk φ hs.plateau (fun U => hat (p i) U * chi U x)
    (fun S => coeff T g (2*k+W) S * chi S x) (fun U h => by simp [hp i U h])]
  simp only [topCoeff, ReviewMask.high, ite_mul, zero_mul]

/-- Keep the actual squared mass of the upper spectrum in the Gram estimate.
Only the integration law R needs a matching hypothesis. -/
theorem y_high {W k j a b : ℕ} {φ : ℤ → ℝ} (hs : Smooth W k φ) {R T : Fn ι}
    (hr : Match R (2*(2*k+W))) (g : Fn ι) (hab : a+b ≤ 2*W) :
    (∑ x, R x * ∑ A : Finset ι, if A.card = a then
      (Y φ (topCoeff T g (2*k+W) j) b A x)^2 else 0) ≤
      (∑ S, (topCoeff T g (2*k+W) j S)^2) *
        (((2*k+W).choose a : ℝ) * (diffBound W k a b)^2) := by
  let J := 2*k+W
  let c := topCoeff T g J j
  let D := diffBound W k a b
  let d (A S : Finset ι) :=
    if A ∈ S.powersetCard a then c S * PathShift.mixed φ a b S.card else 0
  have zero (S : Finset ι) (h : J < S.card) : c S = 0 := by
    simp [c, topCoeff, ReviewMask.high, coeff, not_le.mpr h]
  have row (A : Finset ι) :
      (∑ x, R x * (if A.card = a then (Y φ c b A x)^2 else 0)) = ∑ S, (d A S)^2 := by
    by_cases size : A.card = a
    · have support (S : Finset ι) (h : J < S.card) : d A S = 0 := by simp [d, zero S h]
      have repr (x : Bits ι) : Y φ c b A x = ∑ S, d A S * chi S x := by
        apply sum_congr rfl
        intro S _
        by_cases sub : A ⊆ S <;> simp [d, mem_powersetCard, size, sub, mul_right_comm]
      simp_rw [if_pos size, repr]
      exact gram hr (d A) support
    · simp [d, mem_powersetCard, size]
  have col (S : Finset ι) :
      (∑ A, (d A S)^2) ≤ (c S)^2 * ((J.choose a : ℝ) * D^2) := by
    by_cases small : S.card ≤ J
    · have count : (S.card.choose a : ℝ) ≤ J.choose a := by
        exact_mod_cast Nat.choose_le_choose a small
      have bound := pow_le_pow_left₀ (abs_nonneg _) (hs.deriv a b hab S.card) 2
      rw [sq_abs] at bound
      calc
        _ = ∑ A ∈ S.powersetCard a, (c S * PathShift.mixed φ a b S.card)^2 := by
          rw [← sum_subset (subset_univ (S.powersetCard a))
            (fun A _ h => by rw [show d A S = 0 from if_neg h]; norm_num)]
          exact sum_congr rfl fun A h => by rw [show d A S = _ from if_pos h]
        _ = (c S)^2 * ((S.card.choose a : ℝ) * (PathShift.mixed φ a b S.card)^2) := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_pow, mul_left_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul count bound (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
    · simp [d, zero S (lt_of_not_ge small)]
  change (∑ x, R x * ∑ A : Finset ι, if A.card = a then (Y φ c b A x)^2 else 0) ≤
    (∑ S, (c S)^2) * ((J.choose a : ℝ) * D^2)
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [row]
  rw [sum_comm, sum_mul]
  exact sum_le_sum fun S _ => col S

#print axioms expand_high
#print axioms y_high

end
end CircuitTransfer
