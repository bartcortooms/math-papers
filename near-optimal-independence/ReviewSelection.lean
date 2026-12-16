import ExpectedWitness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Selection in the marked expansion of graded-transfer/circuits/main.md, §3.
The coefficient Y is shared by all children. The selector may inspect x,
but can choose at most one child there. No independence of the selector
from the marked derivatives is required.
-/

namespace Review
open Finset Witness
noncomputable section

private theorem pair_cs {X K : Type} [Fintype X] [Fintype K]
    (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (D Z : X → K → ℝ) :
    (∑ x, P x * ∑ A, D x A * Z x A)^2 ≤
      (∑ x, P x * ∑ A, (D x A)^2) * ∑ x, P x * ∑ A, (Z x A)^2 := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset (X × K))
    (r := fun s => P s.1 * (D s.1 s.2 * Z s.1 s.2))
    (f := fun s => P s.1 * (D s.1 s.2)^2)
    (g := fun s => P s.1 * (Z s.1 s.2)^2)
    (fun s _ => mul_nonneg (hP s.1) (sq_nonneg _))
    (fun s _ => mul_nonneg (hP s.1) (sq_nonneg _))
    (fun _ _ => by ring)
  simpa only [Fintype.sum_prod_type, mul_sum] using cs

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]

/-- Sum of the weighted contractions for one fixed pair of orders a,b. -/
def contraction (P : Fn ι) (pick p : I → Fn ι) (Y : Finset ι → Fn ι) (a b : ℕ) : ℝ :=
  ∑ i, ∑ x, P x * pick i x * ∑ A : Finset ι,
    if A.card = a then marked (p i) A b x * Y A x else 0

private theorem test_nonneg {P : Fn ι} (hP : ∀ x, 0 ≤ P x)
    (Y : Finset ι → Fn ι) (a : ℕ) :
    0 ≤ ∑ x, P x * ∑ A : Finset ι, if A.card = a then (Y A x)^2 else 0 := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (hP x)
  apply sum_nonneg
  intro A _
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- A pointwise maximum suffices even after summing over all children. -/
theorem selected_energy {P : Fn ι} (hP : ∀ x, 0 ≤ P x)
    (pick p : I → Fn ι) (bit : ∀ i x, pick i x = 0 ∨ pick i x = 1)
    (unique : ∀ x i j, pick i x = 1 → pick j x = 1 → i = j)
    (Y : Finset ι → Fn ι) (a b : ℕ) :
    (contraction P pick p Y a b)^2 ≤
      (∑ x, P x * univ.sup' univ_nonempty (fun i => energy (p i) a b x)) *
      (∑ x, P x * ∑ A : Finset ι, if A.card = a then (Y A x)^2 else 0) := by
  let D (x : Bits ι) (A : Finset ι) :=
    if A.card = a then ∑ i, pick i x * marked (p i) A b x else 0
  let Z (x : Bits ι) (A : Finset ι) := if A.card = a then Y A x else 0
  have expand : contraction P pick p Y a b = ∑ x, P x * ∑ A, D x A * Z x A := by
    unfold contraction
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    by_cases h : A.card = a
    · simp only [D, Z, if_pos h, sum_mul, mul_sum, mul_assoc]
    · simp [D, Z, h]
  have point (x : Bits ι) : (∑ A, (D x A)^2) ≤
      univ.sup' univ_nonempty (fun i => energy (p i) a b x) := by
    by_cases yes : ∃ i, pick i x = 1
    · obtain ⟨i, hi⟩ := yes
      apply le_sup'_of_le _ (mem_univ i)
      unfold energy
      apply sum_le_sum
      intro A _
      have collapse : (∑ j, pick j x * marked (p j) A b x) = marked (p i) A b x := by
        rw [sum_eq_single_of_mem i (mem_univ i), hi, one_mul]
        intro j _ hji
        have zero := (bit j x).resolve_right (fun hj => hji (unique x j i hj hi))
        rw [zero, zero_mul]
      by_cases h : A.card = a <;> simp [D, h, collapse]
    · have none (i : I) := (bit i x).resolve_right (fun hi => yes ⟨i, hi⟩)
      obtain ⟨i⟩ := ‹Nonempty I›
      apply le_sup'_of_le _ (mem_univ i)
      unfold energy
      apply sum_le_sum
      intro A _
      by_cases h : A.card = a
      · simpa [D, h, none] using sq_nonneg (marked (p i) A b x)
      · simp [D, h]
  have test (x : Bits ι) (A : Finset ι) :
      (Z x A)^2 = if A.card = a then (Y A x)^2 else 0 := by
    by_cases h : A.card = a <;> simp [Z, h]
  rw [expand]
  apply (pair_cs P hP D Z).trans
  simp_rw [test]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (hP x))
    (test_nonneg hP Y a)

/-- Exact-matching application of the simultaneous derivative estimate.
The finite selection inequality itself does not use matching. -/
theorem selected_simultaneous {α η C : ℝ} (sim : Simultaneous α η C)
    (L W : ℕ) (P : Fn ι) (f p : I → Fn ι)
    (hL : 1 ≤ L) (hW : L ≤ W) (hI : (Fintype.card I : ℝ) ≤ Real.exp (2 * L))
    (hP : ∀ x, 0 ≤ P x) (total : (∑ x, P x) = 1) (hm : Match P (2*W))
    (hf : ∀ i x, f i x = 0 ∨ f i x = 1) (hp : ∀ i, low (p i) W)
    (ha : ∀ i, Approx P (f i) (p i) L) (hj : ∀ i, Joint P (f i) L)
    (hr : ∀ i, Restricted (f i) L W α η)
    (pick : I → Fn ι) (bit : ∀ i x, pick i x = 0 ∨ pick i x = 1)
    (unique : ∀ x i j, pick i x = 1 → pick j x = 1 → i = j)
    (Y : Finset ι → Fn ι) (a b : ℕ) (hab : 1 ≤ a+b) :
    (contraction P pick p Y a b)^2 ≤
      (C * W / ((a+b : ℕ) : ℝ))^(a+2*b) *
      (∑ x, P x * ∑ A : Finset ι, if A.card = a then (Y A x)^2 else 0) := by
  apply (selected_energy hP pick p bit unique Y a b).trans
  exact mul_le_mul_of_nonneg_right
    (sim L W P f p hL hW hI hP total hm hf hp ha hj hr a b hab)
    (test_nonneg hP Y a)

#print axioms selected_energy
#print axioms selected_simultaneous

end
end Review
