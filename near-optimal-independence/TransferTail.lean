import WFourier
import WMask

/-! A restriction inequality for the uniform Fourier spectrum. A tree of
depth D on a subcube cancels against every character using more than D
free coordinates. Consequently the high coefficients of f are unchanged
when f is set to zero on all the easy subcubes. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness

variable {ι : Type} [DecidableEq ι]

/-- Canonical representative of the subcube with free bits S. -/
private def frozen (S : Finset ι) (x : Bits ι) : Bits ι :=
  fun j => if j ∈ S then false else x j

private theorem frozen_eq {S : Finset ι} {x y : Bits ι} :
    frozen S y = frozen S x ↔ ∀ j, j ∉ S → y j = x j := by
  constructor
  · intro h j hj
    simpa [frozen, hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j ∈ S <;> simp [frozen, hj, h]

private theorem child {S : Finset ι} {i : ι} (hi : i ∈ S) (x y : Bits ι) (b : Bool) :
    frozen (S.erase i) y = frozen (S.erase i) (setBit x i b) ↔
      y i = b ∧ frozen S y = frozen S x := by
  rw [frozen_eq, frozen_eq]
  constructor
  · intro h
    refine ⟨by simpa [setBit] using h i (by simp), ?_⟩
    intro j hj
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simpa [setBit, ne] using h j (by simp [hj])
  · rintro ⟨hy, h⟩ j hj
    by_cases eq : j = i
    · subst j
      simp [setBit, hy]
    · have out : j ∉ S := fun hS => hj (mem_erase.mpr ⟨eq, hS⟩)
      simp [setBit, eq, h j out]

private theorem easy_on_cube {f : Fn ι} {D : ℕ} {S : Finset ι} {x : Bits ι}
    (h : Easy f x S D) : ∀ y, frozen S y = frozen S x → Easy f y S D := by
  induction h with
  | @leaf x S d leaf =>
    intro y e
    apply Easy.leaf
    intro z hz
    have ez := (frozen_eq.mpr hz).trans e
    exact (leaf z (frozen_eq.mp ez)).trans (leaf y (frozen_eq.mp e)).symm
  | @query x S d i hi _ ih =>
    intro y e
    apply Easy.query i hi
    intro b
    apply ih b
    rw [child hi]
    refine ⟨by simp [setBit], ?_⟩
    apply Eq.trans _ e
    apply frozen_eq.mpr
    intro j hj
    have ne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
    simp [setBit, ne]

variable [Fintype ι]

private theorem cancel_leaf {f : Fn ι} {x : Bits ι} {S U : Finset ι}
    (leaf : ∀ y : Bits ι, (∀ j, j ∉ S → y j = x j) → f y = f x)
    (nonempty : (U ∩ S).Nonempty) :
    (∑ y, if frozen S y = frozen S x then f y * chi U y else 0) = 0 := by
  obtain ⟨i, hi⟩ := nonempty
  obtain ⟨hu, hs⟩ := mem_inter.mp hi
  let v : Bits ι := fun j => if j = i then false else true
  have inv : Function.Involutive (shift v) := by
    intro y
    funext j
    unfold shift
    cases v j <;> cases y j <;> rfl
  have neg : chi U v = -1 := by
    have rest : (∏ j ∈ U.erase i, sign (v j)) = 1 := by
      apply prod_eq_one
      intro j hj
      simp [v, (mem_erase.mp hj).1, sign]
    rw [chi, ← mul_prod_erase _ _ hu, rest]
    simp [v, sign]
  have same (y : Bits ι) : frozen S (shift v y) = frozen S y := by
    apply frozen_eq.mpr
    intro j hj
    have ne : j ≠ i := fun eq => hj (eq.symm ▸ hs)
    cases h : y j <;> simp [shift, v, ne, h]
  let H := fun y => if frozen S y = frozen S x then f y * chi U y else 0
  have antisym : (∑ y, H y) = ∑ y, -H y := by
    refine Fintype.sum_equiv ⟨shift v, shift v, inv, inv⟩ _ _ ?_
    intro y
    change H y = -H (shift v y)
    unfold H
    rw [same, chi_shift, neg]
    by_cases e : frozen S y = frozen S x
    · rw [if_pos e, if_pos e, leaf y (frozen_eq.mp e),
        leaf _ (frozen_eq.mp ((same y).trans e))]
      ring
    · simp [e]
  rw [sum_neg_distrib] at antisym
  change (∑ y, H y) = 0
  linarith only [antisym]

private theorem cancel_tree {f : Fn ι} {D : ℕ} {x : Bits ι} {S : Finset ι}
    (h : Easy f x S D) (U : Finset ι) (high : D < (U ∩ S).card) :
    (∑ y, if frozen S y = frozen S x then f y * chi U y else 0) = 0 := by
  induction h with
  | leaf leaf => exact cancel_leaf leaf (card_pos.mp (by omega))
  | @query x S d i hi _ ih =>
    have large : d < (U ∩ S.erase i).card := by
      rw [inter_erase, card_erase_eq_ite]
      split <;> omega
    calc
      _ = ∑ b : Bool, ∑ y, if frozen (S.erase i) y = frozen (S.erase i) (setBit x i b)
          then f y * chi U y else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        by_cases e : frozen S y = frozen S x <;> simp [child hi, e]
      _ = 0 := sum_eq_zero fun b _ => ih b large

private theorem high_eq (f : Fn ι) (D : ℕ) (S U : Finset ι)
    (high : D < (U ∩ S).card) :
    hat f U = hat (fun y => f y * bad f D y S) U := by
  classical
  let h := fun y => fair ι * f y * chi U y - fair ι * (f y * bad f D y S) * chi U y
  apply sub_eq_zero.mp
  unfold hat
  rw [← sum_sub_distrib]
  change (∑ y, h y) = 0
  calc
    _ = ∑ z : Bits ι, ∑ y, if frozen S y = z then h y else 0 := by rw [sum_comm]; simp
    _ = 0 := by
      apply sum_eq_zero
      intro z _
      by_cases good : ∃ x, frozen S x = z ∧ Easy f x S D
      · obtain ⟨x, rfl, hx⟩ := good
        apply Eq.trans _ ((congrArg (fun r => fair ι * r) (cancel_tree hx U high)).trans
          (mul_zero _))
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        by_cases e : frozen S y = frozen S x
        · simp [e, h, bad, easy_on_cube hx y e, mul_assoc]
        · simp [e]
      · apply sum_eq_zero
        intro y _
        by_cases e : frozen S y = z
        · have hy : ¬Easy f y S D := fun he => good ⟨y, e, he⟩
          simp [e, h, bad, hy]
        · simp [e]

private theorem fair_norm (f : Fn ι) :
    (∑ U, (hat f U)^2) = ∑ x, fair ι * (f x)^2 := by
  calc
    _ = ∑ U, hat f U * ∑ x, fair ι * f x * chi U x := sum_congr rfl fun _ _ => sq _
    _ = ∑ x, fair ι * f x * ∑ U, hat f U * chi U x := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by simp [inversion, sq, mul_assoc]

/-- Restriction bound for a fixed free set, before averaging over the mask. -/
theorem restriction_mass_fixed (f : Fn ι) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (D : ℕ) (S : Finset ι) :
    (∑ U : Finset ι, if D < (U ∩ S).card then (hat f U)^2 else 0) ≤
      ∑ x, fair ι * bad f D x S := by
  classical
  calc
    _ ≤ ∑ U, (hat (fun y => f y * bad f D y S) U)^2 := by
      apply sum_le_sum
      intro U _
      split
      next h => rw [high_eq f D S U h]
      next => exact sq_nonneg _
    _ ≤ _ := by
      rw [fair_norm]
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      by_cases h : Easy f x S D <;> rcases hf x with e|e <;> simp [bad, h, e]

/-- Average over a product restriction. Each frequency is charged by
the probability that it retains more than D free coordinates. -/
theorem restriction_mass (f : Fn ι) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∑ U, (hat f U)^2 * ∑ S, if D < (U ∩ S).card then mask p S else 0) ≤
      ∑ x, fair ι * ∑ S, mask p S * bad f D x S := by
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun x S => fair ι * (mask p S * bad f D x S))]
  apply sum_le_sum
  intro S _
  have bound := mul_le_mul_of_nonneg_left (restriction_mass_fixed f hf D S) (mask_nn hp hu S)
  simpa only [mul_sum, mul_ite, ite_mul, mul_zero, zero_mul, mul_comm, mul_assoc,
    mul_left_comm] using bound

#print axioms restriction_mass_fixed
#print axioms restriction_mass

end
end CircuitTransfer
