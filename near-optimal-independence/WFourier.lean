import WDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Walsh inversion and independent signs with prescribed means. The identity
for law is polynomial, so its means need not belong to the unit interval.
-/
namespace Witness
noncomputable section
open Finset

theorem fair_nn (ι : Type) [Fintype ι] : 0 ≤ fair ι :=
  prod_nonneg fun _ _ => by norm_num

theorem fair_total (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ _x : Bits ι, fair ι) = 1 := by
  let g := fun (_ : ι) (_ : Bool) => (1/2 : ℝ)
  change (∑ x : Bits ι, ∏ i, g i (x i)) = 1
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) g]
  apply prod_eq_one
  intro i _
  norm_num [g]

variable {ι : Type}

theorem chi_shift (U : Finset ι) (x v : Bits ι) :
    chi U (shift x v) = chi U x * chi U v := by
  rw [chi,chi,chi,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold shift sign
  cases x i <;> cases v i <;> simp

variable [Fintype ι]

private theorem delta (x y : Bits ι) :
    fair ι * (∑ U : Finset ι, chi U x * chi U y) =
      if x = y then 1 else 0 := by
  let m := fun i => sign (x i) * sign (y i)
  have expand : (∑ U : Finset ι, chi U x * chi U y) = ∏ i, (1 + m i) := by
    rw [prod_one_add,powerset_univ]
    simp only [chi,m,prod_mul_distrib]
  rw [expand,fair,← prod_mul_distrib]
  split
  next eq =>
    subst y
    apply prod_eq_one
    intro i _
    cases h : x i <;> norm_num [m,sign,h]
  next ne =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi <;>
      norm_num [m,sign,hx,hy]

variable [DecidableEq ι]

theorem inversion (g : Fn ι) (x : Bits ι) : (∑ U, hat g U * chi U x) = g x := by
  calc
    _ = ∑ y, g y * (fair ι * ∑ U, chi U y * chi U x) := by
      simp only [hat,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro U _
      ring
    _ = _ := by simp [delta]

theorem law_chi (u : ι → ℝ) (U : Finset ι) :
    (∑ v, law u v * chi U v) = ∏ i ∈ U, u i := by
  let a := fun (i : ι) (b : Bool) => if i ∈ U then sign b else 1
  let g := fun (i : ι) (b : Bool) => ((1 + sign b * u i)/2) * a i b
  have ext (v : Bits ι) : chi U v = ∏ i, a i (v i) := by
    rw [← prod_subset (subset_univ U) (fun i _ h => by simp [a,h])]
    exact prod_congr rfl fun i hi => by simp [a,hi]
  calc
    _ = ∑ v : Bits ι, ∏ i, g i (v i) := by
      simp only [law,ext,g,prod_mul_distrib]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum (κ := fun _ : ι => Bool) g).symm
    _ = ∏ i, if i ∈ U then u i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ U <;> simp [g,a,hi,sign] <;> ring
    _ = _ := by simp

theorem law_total (u : ι → ℝ) : ∑ v, law u v = 1 := by
  simpa [chi] using law_chi u ∅

end
end Witness
