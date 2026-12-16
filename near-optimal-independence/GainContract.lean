import GainDefs
import TransferLaw

/-! Project the marked sum after selection. The test Y sees only high
frequencies, so this projection preserves the contraction exactly. -/
namespace CircuitTransfer
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι]

private theorem projected_norm (j : ℕ) (g : Fn ι) :
    (∑ x, Q ι x * (ReviewMask.project j g x)^2) = tailSq j g := by
  have support (S : Finset ι) (h : Fintype.card ι < S.card) :
      ReviewMask.high j (hat g) S = 0 := (not_lt_of_ge (card_le_univ S) h).elim
  unfold ReviewMask.project ReviewMask.walsh
  rw [gram (match_Q ι (2*Fintype.card ι)) _ support, tailSq, upperSets, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases size : j ≤ S.card <;> simp [ReviewMask.high, size]

private theorem pair_y {j : ℕ} (g : Fn ι) (φ : ℤ → ℝ) (c : Finset ι → ℝ)
    (hc : ∀ S : Finset ι, S.card < j → c S = 0) (b : ℕ) (A : Finset ι) :
    (∑ x, Q ι x * (g x * Y φ c b A x)) =
      ∑ x, Q ι x * (ReviewMask.project j g x * Y φ c b A x) := by
  let d := fun S : Finset ι =>
    if A ⊆ S then c S * PathShift.mixed φ A.card b S.card else 0
  have hd (S : Finset ι) (h : S.card < j) : d S = 0 := by simp [d, hc S h]
  have expand : Y φ c b A = ReviewMask.walsh d := by
    funext x
    apply sum_congr rfl
    intro S _
    by_cases sub : A ⊆ S <;> simp [d, sub, mul_right_comm]
  rw [expand]
  exact ReviewMask.pair_project j g d hd

private theorem marked_cs (L : Finset (Finset ι)) (D Z : Finset ι → Fn ι) :
    (∑ A ∈ L, ∑ x, Q ι x * (D A x * Z A x))^2 ≤
      (∑ A ∈ L, ∑ x, Q ι x * (D A x)^2) * (∑ A ∈ L, ∑ x, Q ι x * (Z A x)^2) := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (L ×ˢ (univ : Finset (Bits ι)))
    (r := fun s => Q ι s.2 * (D s.1 s.2 * Z s.1 s.2))
    (f := fun s => Q ι s.2 * (D s.1 s.2)^2)
    (g := fun s => Q ι s.2 * (Z s.1 s.2)^2)
    (fun s _ => mul_nonneg (fair_nn ι) (sq_nonneg _))
    (fun s _ => mul_nonneg (fair_nn ι) (sq_nonneg _))
    (fun _ _ => by ring)
  simpa only [sum_product] using cs

/-- No constraint on the selector is needed for this inequality. -/
theorem projected_contraction [Fintype I] {j a b : ℕ} (pick p : I → Fn ι)
    (φ : ℤ → ℝ) (c : Finset ι → ℝ) (hc : ∀ S : Finset ι, S.card < j → c S = 0) :
    (Review.contraction (Q ι) pick p (Y φ c b) a b)^2 ≤
      (∑ A : Finset ι, if A.card = a then tailSq j (chosenMark pick p A b) else 0) *
      (∑ x, Q ι x * ∑ A : Finset ι, if A.card = a then (Y φ c b A x)^2 else 0) := by
  let L := univ.filter (fun A : Finset ι => A.card = a)
  let D := fun A => ReviewMask.project j (chosenMark pick p A b)
  have expand : Review.contraction (Q ι) pick p (Y φ c b) a b =
      ∑ A ∈ L, ∑ x, Q ι x * (D A x * Y φ c b A x) := by
    calc
      _ = ∑ A ∈ L, ∑ x, Q ι x * (chosenMark pick p A b x * Y φ c b A x) := by
        unfold Review.contraction
        rw [sum_comm, sum_comm (s := L)]
        apply sum_congr rfl
        intro x _
        simp only [← sum_filter, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro A _
        simp only [chosenMark, sum_mul, mul_sum, mul_assoc]
      _ = _ := sum_congr rfl fun A _ => pair_y _ φ c hc b A
  rw [expand]
  apply (marked_cs L D (Y φ c b)).trans_eq
  congr 1
  · simp only [D, projected_norm, ← sum_filter, L]
  · simp only [← sum_filter, mul_sum, L]
    rw [sum_comm]

#print axioms projected_contraction

end CircuitTransfer
