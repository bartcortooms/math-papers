import ExpectedWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
Product masks on a finite ground set. Algebraic identities include
the deterministic endpoints. Only positivity uses a bias in [0,1].
-/
namespace Witness
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mask_nn {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (R : Finset ι) : 0 ≤ mask p R :=
  prod_nonneg fun _ _ => by split; exact hp; exact sub_nonneg.mpr hu

/-- Expand the product of the one-coordinate averages by the chosen coordinates. -/
theorem mask_mul (p : ℝ) (f : ι → Bool → ℝ) :
    (∑ R : Finset ι, mask p R * ∏ i : ι, f i (decide (i ∈ R))) =
      ∏ i : ι, (p * f i true + (1-p)*f i false) := by
  rw [prod_add (fun i => p*f i true) (fun i => (1-p)*f i false),powerset_univ]
  apply sum_congr rfl
  intro R _
  unfold mask
  rw [← prod_mul_distrib,← prod_sdiff (subset_univ R),mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [hi]
  · exact prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]

theorem mask_total (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ R : Finset ι, mask p R) = 1 := by
  simpa using mask_mul p (fun (_ : ι) _ => 1)

theorem mask_subset (p : ℝ) (A : Finset ι) :
    (∑ R : Finset ι, if A ⊆ R then mask p R else 0) = p^A.card := by
  let f (i : ι) (b : Bool) : ℝ := if i ∈ A then if b then 1 else 0 else 1
  have test (R : Finset ι) :
      (∏ i : ι, f i (decide (i ∈ R))) = if A ⊆ R then 1 else 0 := by
    split
    · rename_i sub
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ A
      · simp [f,hi,sub hi]
      · simp [f,hi]
    · rename_i no
      obtain ⟨i,hi,out⟩ := not_subset.mp no
      exact prod_eq_zero (mem_univ i) (by simp [f,hi,out])
  have eval (i : ι) : p * f i true + (1-p)*f i false = if i ∈ A then p else 1 := by
    by_cases h : i ∈ A <;> simp [f,h]
  have e := mask_mul p f
  simp_rw [test,eval] at e
  rw [← prod_subset (subset_univ A) (fun i _ hi => if_neg hi)] at e
  simpa [mul_ite] using e

private theorem inter_mul (p q : ℝ) (f : ι → Bool → ℝ) :
    (∑ R, mask p R * ∑ S, mask q S * ∏ i, f i (decide (i ∈ R ∩ S))) =
      ∑ S, mask (p*q) S * ∏ i, f i (decide (i ∈ S)) := by
  let g (i : ι) (b : Bool) := q*f i b + (1-q)*f i false
  have inner (R : Finset ι) :
      (∑ S, mask q S * ∏ i, f i (decide (i ∈ R ∩ S))) =
        ∏ i, g i (decide (i ∈ R)) := by
    have eq (S : Finset ι) (i : ι) :
        decide (i ∈ R ∩ S) = (decide (i ∈ R) && decide (i ∈ S)) := by
      by_cases hi : i ∈ R <;> simp [hi]
    simp_rw [eq]
    simpa [g] using mask_mul q (fun i b => f i (decide (i ∈ R) && b))
  simp_rw [inner]
  rw [mask_mul,mask_mul]
  apply prod_congr rfl
  intro i _
  unfold g
  ring

private theorem atom (R T : Finset ι) :
    (∏ i, if decide (i ∈ R) = decide (i ∈ T) then (1:ℝ) else 0) =
      if R = T then 1 else 0 := by
  by_cases same : R = T
  · simp [same]
  rw [if_neg same]
  have diff : ∃ i, decide (i ∈ R) ≠ decide (i ∈ T) := by
    by_contra! h
    exact same (Finset.ext fun i => by simpa using h i)
  obtain ⟨i,hi⟩ := diff
  exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Intersecting independent masks multiplies their retention probabilities. -/
theorem mask_thin (p q : ℝ) (f : Finset ι → ℝ) :
    (∑ R, mask p R * ∑ S, mask q S * f (R ∩ S)) =
      ∑ S, mask (p*q) S * f S := by
  have point (T : Finset ι) :
      mask (p*q) T = ∑ R, mask p R * ∑ S, mask q S * (if R ∩ S = T then 1 else 0) := by
    have e := inter_mul p q (fun i b => if b = decide (i ∈ T) then 1 else 0)
    simp_rw [atom] at e
    simpa [mul_ite] using e.symm
  symm
  simp_rw [point,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  rw [← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [mul_ite,ite_mul]

/-- Pair a set missing i with the set obtained by adding i. -/
theorem mask_coord (p : ℝ) (i : ι) (f : Finset ι → ℝ)
    (h : ∀ R, f (R.erase i) = f R) :
    (∑ R : Finset ι, mask p R * (if i ∈ R then f R else 0)) =
      p * ∑ R, mask p R * f R := by
  let D := (univ : Finset ι).erase i
  have no : i ∉ D := notMem_erase i _
  have both (g : Finset ι → ℝ) :
      (∑ R, g R) = ∑ R ∈ D.powerset, (g R + g (insert i R)) := by
    rw [sum_add_distrib,← sum_powerset_insert no,show insert i D = univ from
      insert_erase (mem_univ i),powerset_univ]
  rw [both,both,mul_sum]
  apply sum_congr rfl
  intro R hR
  have hi := notMem_mono (mem_powerset.mp hR) no
  have same : f (insert i R) = f R := by simpa [hi] using (h (insert i R)).symm
  let c := ∏ j ∈ D, if j ∈ R then p else 1-p
  have first : mask p R = c * (1-p) := by
    unfold mask
    rw [← prod_erase_mul _ _ (mem_univ i),if_neg hi]
  have second : mask p (insert i R) = c * p := by
    unfold mask
    rw [← prod_erase_mul _ _ (mem_univ i),if_pos (mem_insert_self _ _)]
    congr 1
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [if_neg hi,if_pos (mem_insert_self _ _),same,first,second]
  ring

end
end Witness
