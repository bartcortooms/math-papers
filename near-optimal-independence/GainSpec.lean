import GainDefs

/-! Walsh transforms in the shift variable and in the original center.
Taking a coefficient in the center turns a selected family into one
polynomial on shifts. Apply the ordinary pointwise derivative lemma to
this polynomial at the identity shift. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

private def wt (pick : I → Fn ι) (S : Finset ι) (x : Bits ι) (i : I) :=
  fair ι * pick i x * chi S x

private theorem pool (pick p : I → Fn ι) (S : Finset ι) :
    hat (fun x => ∑ i, pick i x * p i x) S = ∑ x, ∑ i, wt pick S x i * p i x := by
  simp only [hat, wt, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem spec_hat (pick p : I → Fn ι) (S U : Finset ι) :
    hat (spec pick p S) U =
      ∑ x, ∑ i, wt pick S x i * (hat (p i) U * chi U x) := by
  have rep (v : Bits ι) : spec pick p S v =
      ∑ x, ∑ i, wt pick S x i * p i (shift v x) := by
    have swap (x : Bits ι) : shift x v = shift v x := by
      funext j
      simp only [shift]
      cases x j <;> cases v j <;> rfl
    unfold spec chosen
    simp_rw [swap]
    exact pool pick (fun i x => p i (shift v x)) S
  unfold hat
  simp_rw [rep, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul]
  change _ = wt pick S x i * (hat (p i) U * chi U x)
  rw [← ReviewBridge.hat_shift, hat, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem spec_low {W : ℕ} (pick p : I → Fn ι) (hp : ∀ i, low (p i) W)
    (S : Finset ι) : low (spec pick p S) W := by
  intro U hu
  simp only [spec_hat, fun i => hp i U hu, zero_mul, mul_zero, sum_const_zero]

theorem spec_mark (pick p : I → Fn ι) (S A : Finset ι) (b : ℕ) :
    marked (spec pick p S) A b (fun _ => true) = hat (chosenMark pick p A b) S := by
  have ident (U : Finset ι) : chi U (fun _ => true) = 1 := by simp [chi,sign]
  change _ = hat (fun x => ∑ i, pick i x * (fun i => marked (p i) A b) i x) S
  rw [pool]
  simp only [marked, spec_hat, ident, mul_one, mul_sum, sum_mul, mul_ite, mul_zero]
  have exchange (g : Bits ι → I → Finset ι → ℝ) :
      (∑ x, ∑ i, ∑ U, g x i U) = ∑ U, ∑ x, ∑ i, g x i U := by
    rw [sum_comm (s := (univ : Finset (Finset ι)))]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [exchange]
  apply sum_congr rfl
  intro U _
  by_cases h : A ⊆ U
  · simp only [if_pos h]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp [h]

theorem spec_sum (pick p : I → Fn ι) (j a b : ℕ) :
    (∑ S ∈ upperSets ι j, energy (spec pick p S) a b (fun _ => true)) =
      ∑ A : Finset ι, if A.card = a then tailSq j (chosenMark pick p A b) else 0 := by
  simp only [energy, spec_mark]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = a <;> simp [h,tailSq]

#print axioms spec_sum
end
end CircuitTransfer
