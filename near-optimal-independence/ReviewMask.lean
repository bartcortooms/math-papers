import ExpectedWitness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
High Fourier support in §§2 and 5 of graded-transfer/circuits/error.md.
The cutoff has integer domain as in PathShift. For the pairing the cube
and its uniform mass are those of ExpectedWitness.
-/
namespace ReviewMask
noncomputable section
open Finset Witness
variable {ι : Type} [DecidableEq ι]

/-- Discard the frequencies strictly below j. -/
def high (j : ℕ) (c : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if j ≤ S.card then c S else 0

/-- The two cutoff values in (7) agree when the original support is
below k-W+1. The support after multiplication is the symmetric difference. -/
theorem phi_zero {W k : ℕ} (hw : W ≤ k) (φ : ℤ → ℝ)
    (hφ : ∀ s : ℕ, s ≤ k → φ s = 1) (S U : Finset ι)
    (hs : S.card < k-W+1) (hu : U.card ≤ W) :
    φ S.card - φ ((S ∪ U) \ (S ∩ U)).card = 0 := by
  have hd : ((S ∪ U) \ (S ∩ U)).card ≤ k :=
    (card_le_card sdiff_subset).trans ((card_union_le S U).trans (by omega))
  rw [hφ S.card (by omega), hφ _ hd, sub_self]

variable [Fintype ι]

/-- Apply the mask before the mixed differences are expanded.
Here the subtraction order is the one in PathShift.Grouped. -/
theorem cutoff_mask {W k : ℕ} (hw : W ≤ k) (φ : ℤ → ℝ)
    (hφ : ∀ s : ℕ, s ≤ k → φ s = 1) (x y : Finset ι → ℝ)
    (hx : ∀ U, W < U.card → x U = 0) :
    (∑ S : Finset ι, y S * ∑ U : Finset ι, x U *
        (φ ((S ∪ U) \ (S ∩ U)).card - φ S.card)) =
      ∑ S : Finset ι, high (k-W+1) y S * ∑ U : Finset ι, x U *
        (φ ((S ∪ U) \ (S ∩ U)).card - φ S.card) := by
  apply sum_congr rfl
  intro S _
  by_cases hs : k-W+1 ≤ S.card
  · simp [high, hs]
  · rw [high, if_neg hs, zero_mul]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro U _
    by_cases hu : W < U.card
    · rw [hx U hu, zero_mul]
    · rw [sub_eq_zero.mp (phi_zero hw φ hφ S U (not_le.mp hs) (not_lt.mp hu)),
          sub_self, mul_zero]

def walsh (c : Finset ι → ℝ) (x : Bits ι) : ℝ :=
  ∑ S, c S * chi S x

def project (j : ℕ) (f : Fn ι) : Fn ι :=
  walsh (high j (hat f))

private theorem pair_chi (S U : Finset ι) :
    (∑ x, fair ι * (chi S x * chi U x)) = if S = U then 1 else 0 := by
  let a := fun (T : Finset ι) (i : ι) (b : Bool) => if i ∈ T then sign b else 1
  let g := fun i b => (1/2 : ℝ) * (a S i b * a U i b)
  have extend (x : Bits ι) (T : Finset ι) : chi T x = ∏ i, a T i (x i) := by
    rw [← prod_subset (subset_univ T) (fun i _ h => by simp [a, h])]
    exact prod_congr rfl fun i hi => by simp [a, hi]
  have joint (x : Bits ι) : fair ι * (chi S x * chi U x) = ∏ i, g i (x i) := by
    simp only [extend, fair, g, prod_mul_distrib]
  simp_rw [joint]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) g]
  by_cases eq : S = U
  · rw [if_pos eq]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ U <;> norm_num [g, a, eq, hi, sign]
  · rw [if_neg eq]
    have diff : ∃ i, ¬ (i ∈ S ↔ i ∈ U) := by
      by_contra! same
      exact eq (Finset.ext same)
    obtain ⟨i, hi⟩ := diff
    apply prod_eq_zero (mem_univ i)
    by_cases h : i ∈ S
    · have h' : i ∉ U := fun hu => hi (iff_of_true h hu)
      norm_num [g, a, h, h', sign]
    · have h' : i ∈ U := by by_contra hn; exact hi (iff_of_false h hn)
      norm_num [g, a, h, h', sign]

theorem hat_walsh (c : Finset ι → ℝ) (U : Finset ι) :
    hat (walsh c) U = c U := by
  calc
    _ = ∑ S, c S * ∑ x, fair ι * (chi S x * chi U x) := by
      simp only [hat, walsh, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by simp [pair_chi]

theorem project_walsh (j : ℕ) (c : Finset ι → ℝ) (hc : ∀ S, S.card < j → c S = 0) :
    project j (walsh c) = walsh c := by
  unfold project
  congr 1
  funext S
  by_cases hs : j ≤ S.card
  · simp [high, hs, hat_walsh]
  · simp [high, hs, hc S (not_le.mp hs)]

private theorem pair_walsh (f : Fn ι) (c : Finset ι → ℝ) :
    (∑ x, fair ι * (f x * walsh c x)) = ∑ S, c S * hat f S := by
  simp only [walsh, hat, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  exact sum_congr rfl fun x _ => by ring

/-- For the fair law the selected factor f can be projected *after*
selection whenever the second factor has only high frequencies. -/
theorem pair_project (j : ℕ) (f : Fn ι) (c : Finset ι → ℝ)
    (hc : ∀ S, S.card < j → c S = 0) :
    (∑ x, fair ι * (f x * walsh c x)) =
      ∑ x, fair ι * (project j f x * walsh c x) := by
  rw [pair_walsh, pair_walsh]
  apply sum_congr rfl
  intro S _
  by_cases hs : j ≤ S.card
  · simp [project, hat_walsh, high, hs]
  · simp [hc S (not_le.mp hs)]

theorem pair_masked (j : ℕ) (f : Fn ι) (c : Finset ι → ℝ) :
    (∑ x, fair ι * (f x * walsh (high j c) x)) =
      ∑ x, fair ι * (project j f x * walsh (high j c) x) :=
  pair_project j f _ fun _ hs => if_neg (not_le.mpr hs)

#print axioms phi_zero
#print axioms cutoff_mask
#print axioms project_walsh
#print axioms pair_project
#print axioms pair_masked

end
end ReviewMask
