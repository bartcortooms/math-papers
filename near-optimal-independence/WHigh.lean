import WMask
import WMon
import WGram
import Mathlib.Tactic.Positivity

/-!
Second-moment control of high modes. For each fixed auxiliary mask and
sign vector the multiplier is diagonal in the Walsh basis. Its support
test is covered by the events that a given k-subset survives.
-/
namespace Witness
open Finset
noncomputable section

private theorem average_swap {X Y : Type} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (f : X → Y → ℝ) :
    (∑ x, p x * ∑ y, q y * f x y) = ∑ y, q y * ∑ x, p x * f x y := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem average_cycle {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (q : Y → ℝ) (r : Z → ℝ) (f : X → Y → Z → ℝ) :
    (∑ x, p x * ∑ y, q y * ∑ z, r z * f x y z) =
      ∑ y, q y * ∑ z, r z * ∑ x, p x * f x y z := by
  rw [average_swap]
  apply sum_congr rfl
  intro y _
  rw [average_swap]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W L k : ℕ}

private theorem cm_average (van : GridVanish) (G : Grid W)
    {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hk : k ≤ W) (U : Finset ι) (size : U.card ≤ W) :
    (∑ R, mask δ R * ∑ z, fair ι * (cm G k R z U)^2) ≤ 4 * (W.choose k : ℝ) * δ^k := by
  let T := U.powersetCard k
  let charge (R : Finset ι) := ∑ A ∈ T, if A ⊆ R then (4:ℝ) else 0
  have bound (R : Finset ι) (z : Bits ι) : (cm G k R z U)^2 ≤ charge R := by
    have pos (A : Finset ι) (_ : A ∈ T) : 0 ≤ if A ⊆ R then (4:ℝ) else 0 := by
      split <;> norm_num
    by_cases small : (U ∩ R).card < k
    · rw [cm_zero van G hk R z U small,zero_pow (by decide : 2 ≠ (0:ℕ))]
      exact sum_nonneg pos
    obtain ⟨A,sub,num⟩ := exists_subset_card_eq (le_of_not_gt small)
    have mem : A ∈ T := mem_powersetCard.mpr ⟨Subset.trans sub inter_subset_left,num⟩
    have cover := single_le_sum pos mem
    rw [if_pos (Subset.trans sub inter_subset_right)] at cover
    apply le_trans _ cover
    have cost := pow_le_pow_left₀ (abs_nonneg _) (cm_le G hk R z U) 2
    simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using cost
  calc
    _ ≤ ∑ R, mask δ R * charge R := by
      apply sum_le_sum
      intro R _
      apply mul_le_mul_of_nonneg_left _ (mask_nn hd hu R)
      calc
        _ ≤ ∑ _z : Bits ι, fair ι * charge R :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bound R z) (fair_nn ι)
        _ = _ := by rw [← sum_mul,fair_total,one_mul]
    _ = ∑ _A ∈ T, δ^k * 4 := by
      simp only [charge,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro A hA
      have num := (mem_powersetCard.mp hA).2
      have cost := mask_subset δ A
      rw [num] at cost
      rw [← cost,sum_mul]
      exact sum_congr rfl fun R _ => by by_cases h : A ⊆ R <;> simp [h]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show T.card = U.card.choose k from card_powersetCard k U]
      have h : (U.card.choose k : ℝ) ≤ W.choose k := by exact_mod_cast Nat.choose_le_choose k size
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ δ^k * 4)).trans_eq (by ring)

theorem approx_fourier {P f g : Fn ι} (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hm : Match P (2*W)) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hg : low g W) (ha : Approx P f g L) : (∑ U, (hat g U)^2) ≤ 4 := by
  have identity (x : Bits ι) : shift x (fun _ => true) = x := by
    funext j
    unfold shift
    cases x j <;> rfl
  have err := ha (fun _ => true)
  simp_rw [identity] at err
  have small : Real.exp (-200 * (L : ℝ)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have point (x) : (g x)^2 ≤ 2*((g x - f x)^2)+2 := by
    rcases hf x with h|h
    · rw [h]; nlinarith only [sq_nonneg (g x)]
    · rw [h]; nlinarith only [sq_nonneg (g x-2)]
  rw [← gram hm _ hg]
  simp_rw [inversion]
  calc
    _ ≤ ∑ x, P x * (2*((g x - f x)^2)+2) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (hP x)
    _ = 2 * (∑ x, P x * (g x - f x)^2) + (∑ x, P x)*2 := by
      rw [mul_sum,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith only [h1,err,small]

theorem high_B (van : GridVanish) (G : Grid W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {P g : Fn ι}
    (hm : Match P (2*W)) (hg : low g W) (hg4 : (∑ U, (hat g U)^2) ≤ 4) (hk : k ≤ W) :
    (∑ x, P x * B G k δ g x) ≤ 16 * (W.choose k : ℝ) * δ^k := by
  have inner (R : Finset ι) (z : Bits ι) :
      (∑ x, P x * (part G k g x R z)^2) = ∑ U, (hat g U)^2 * (cm G k R z U)^2 := by
    have supported (U : Finset ι) (hU : W < U.card) : hat g U * cm G k R z U = 0 := by
      rw [hg U hU,zero_mul]
    simp_rw [part_expansion]
    rw [gram hm _ supported]
    simp only [mul_pow]
  unfold B
  rw [average_cycle P (mask δ) (fun _ : Bits ι => fair ι) (fun x R z => (part G k g x R z)^2)]
  simp_rw [inner]
  rw [← average_cycle (fun U => (hat g U)^2) (mask δ) (fun _ : Bits ι => fair ι)
    (fun U R z => (cm G k R z U)^2)]
  calc
    _ ≤ ∑ U, (hat g U)^2 * (4 * (W.choose k : ℝ) * δ^k) := by
      apply sum_le_sum
      intro U _
      by_cases size : U.card ≤ W
      · exact mul_le_mul_of_nonneg_left (cm_average van G hd hu hk U size) (sq_nonneg _)
      · simp [hg U (lt_of_not_ge size)]
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hg4
        (by positivity : 0 ≤ 4 * (W.choose k : ℝ) * δ^k)).trans_eq (by ring)

end
end Witness
