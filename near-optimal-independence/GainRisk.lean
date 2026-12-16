import GainDefs
import TransferRisk

/-!
Use the first restriction for both child families, related by a fixed
translation. The second switching estimate is conditional on both
families having short trees on the same restricted cube.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [DecidableEq ι]

private theorem shift_tree {g : Fn ι} {x : Bits ι} {S : Finset ι} {D : ℕ}
    (v : Bits ι) (h : Easy g (shift x v) S D) :
    Easy (fun z => g (shift z v)) x S D := by
  generalize he : shift x v = y at h
  induction h generalizing x with
  | @leaf y S D h =>
    subst y
    apply Easy.leaf
    intro z hz
    apply h
    intro j hj
    simp [shift, hz j hj]
  | @query y S D i hi _ ih =>
    subst y
    apply Easy.query i hi
    intro b
    refine ih (b == v i) ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp [shift, setBit]
    · simp [shift, setBit, hj]

private theorem bad_nn (g : Fn ι) (D : ℕ) (x : Bits ι) (S : Finset ι) :
    0 ≤ bad g D x S := by
  unfold bad
  split <;> norm_num

private theorem one_failure {I : Type} [Fintype I] (f : I → Fn ι)
    {x : Bits ι} {S : Finset ι} {D : ℕ} (h : ¬ ∀ i, Easy (f i) x S D) :
    1 ≤ ∑ i, bad (f i) D x S := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have single : bad (f i) D x S ≤ ∑ j, bad (f j) D x S :=
    single_le_sum (f := fun j => bad (f j) D x S) (fun j _ => bad_nn _ _ _ _) (mem_univ i)
  rwa [bad, if_neg hi] at single

variable [Fintype ι]

private theorem unit_risk (g : Fn ι) (t : ℕ) {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    risk g t q ≤ 1 := by
  calc
    _ ≤ ∑ x : Bits ι, fair ι * ∑ S : Finset ι, mask q S * 1 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (mask_nn hq hu S)
      unfold bad
      split <;> norm_num
    _ = _ := by simp only [mul_one, mask_total, fair_total]

private theorem sum_risks {I : Type} [Fintype I] (f : I → Fn ι)
    (D : ℕ) (q : ℝ) :
    (∑ x, fair ι * ∑ S, mask q S * ∑ i, bad (f i) D x S) = ∑ i, risk (f i) D q := by
  unfold risk
  rw [sum_comm (f := fun i x => fair ι * ∑ S, mask q S * bad (f i) D x S)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_comm (f := fun i S => mask q S * bad (f i) D x S)]
  simp only [mul_sum]

theorem chosen_risk {I : Type} [Fintype I] [Nonempty I] {L W : ℕ}
    {F : Fn ι} {pick f p : I → Fn ι} (hl : 1 ≤ L) (hw : L ≤ W)
    (fam : Family L W F pick f p) (v : Bits ι) (t : ℕ)
    (hs : ∀ (x : Bits ι) (S : Finset ι),
      (∀ i, Easy (f i) x S (2048*L)) →
      (∀ i, Easy (fun z => f i (shift z v)) x S (2048*L)) →
      risk (specialize (chosen pick f v) x S) t (1/(128*((2*(2048*L):ℕ):ℝ))) ≤
        2*(1/2:ℝ)^t) :
    risk (chosen pick f v) t (1/(524288*(W:ℝ))) ≤
      2*Real.exp (-198*(L:ℝ)) + 2*(1/2:ℝ)^t := by
  let D := 2048*L
  let u := (L:ℝ)/W
  let q := 1/(128*((2*D:ℕ):ℝ))
  let E := 2*(1/2:ℝ)^t
  let A (x : Bits ι) (S : Finset ι) := ∑ i, bad (f i) D x S
  have lp : 0 < (L:ℝ) := by exact_mod_cast hl
  have wp : 0 < (W:ℝ) := by exact_mod_cast hl.trans hw
  have up : 0 ≤ u := div_nonneg lp.le wp.le
  have uu : u ≤ 1 := (div_le_one wp).mpr (by exact_mod_cast hw)
  have qp : 0 ≤ q := by unfold q; positivity
  have qu : q ≤ 1 := by
    have a : (1:ℝ) ≤ ((2*D:ℕ):ℝ) := by unfold D; exact_mod_cast (by omega : 1 ≤ 2*(2048*L))
    exact (div_le_one (by positivity)).mpr (by linarith)
  have eq : 1/(524288*(W:ℝ)) = u*q := by
    unfold u q D
    push_cast
    field_simp
    ring
  have nn (x : Bits ι) (S : Finset ι) : 0 ≤ A x S :=
    sum_nonneg (fun _ _ => bad_nn _ _ _ _)
  have ee : 0 ≤ E := by unfold E; positivity
  have point (x : Bits ι) (S : Finset ι) :
      risk (specialize (chosen pick f v) x S) t q ≤ A x S + A (shift x v) S + E := by
    by_cases h : ∀ i, Easy (f i) x S D
    · by_cases k : ∀ i, Easy (f i) (shift x v) S D
      · exact (hs x S h (fun i => shift_tree v (k i))).trans
          (le_add_of_nonneg_left (add_nonneg (nn x S) (nn _ S)))
      · exact (unit_risk _ t qp qu).trans
          ((one_failure f k).trans ((le_add_of_nonneg_left (nn x S)).trans
            (le_add_of_nonneg_right ee)))
    · exact (unit_risk _ t qp qu).trans
        ((one_failure f h).trans ((le_add_of_nonneg_right (nn _ S)).trans
          (le_add_of_nonneg_right ee)))
  have floor : ⌊(2048:ℝ)*L⌋₊ = 2048*L := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2048*L)
  have each (i : I) : risk (f i) D u ≤ Real.exp (-200*(L:ℝ)) := by
    have a := fam.restricted i u up (by unfold u; norm_num)
    rw [floor] at a
    exact a
  have first : (∑ x, fair ι * ∑ S, mask u S * A x S) ≤ Real.exp (-198*(L:ℝ)) := by
    calc
      _ = ∑ i, risk (f i) D u := sum_risks f D u
      _ ≤ ∑ _i : I, Real.exp (-200*(L:ℝ)) := sum_le_sum (fun i _ => each i)
      _ = (Fintype.card I:ℝ) * Real.exp (-200*(L:ℝ)) := by simp
      _ ≤ Real.exp (2*L) * Real.exp (-200*(L:ℝ)) :=
        mul_le_mul_of_nonneg_right fam.card (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let e : Bits ι ≃ Bits ι :=
    ⟨fun x => shift x v, fun x => shift x v,
      fun x => ReviewBridge.shift_twice x v, fun x => ReviewBridge.shift_twice x v⟩
  have second : (∑ x, fair ι * ∑ S, mask u S * A (shift x v) S) ≤ Real.exp (-198*(L:ℝ)) :=
    (Equiv.sum_comp e (fun x => fair ι * ∑ S, mask u S * A x S)).trans_le first
  rw [eq, risk_comp]
  calc
    _ ≤ ∑ x, fair ι * ∑ S, mask u S * (A x S + A (shift x v) S + E) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point x S) (mask_nn up uu S)
    _ = (∑ x, fair ι * ∑ S, mask u S * A x S) +
        (∑ x, fair ι * ∑ S, mask u S * A (shift x v) S) + E := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, mask_total, fair_total, one_mul]
    _ ≤ _ := by rw [two_mul (Real.exp _)]; exact add_le_add (add_le_add first second) le_rfl

#print axioms chosen_risk

end
end CircuitTransfer
