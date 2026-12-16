import FormulaPositive
import FormulaCount

/-!
Select a single map and target simultaneously. We pay one unit for
each forbidden short sum, including an empty sum equal to the target,
and scale the positive miss probability by the reciprocal tolerance.
-/
namespace SharpSpan.Dyadic
open Finset ShortCount
noncomputable section
open scoped Classical

theorem formula_pair {Ω α W : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] {t : ℕ} (ht : 1 ≤ t)
    (hm : Fintype.card α = 4096*t) (hw : Fintype.card W = 2^(128*t))
    (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W) (kernel : ShortCount.KernelLaw A) :
    ∃ (ω : Ω) (u : W), u ≠ 0 ∧
      (∀ S : Finset α, S.Nonempty → S.card ≤ 2*t →
        A ω (shortInc S) ≠ 0 ∧ A ω (shortInc S) ≠ u) ∧
      (∑ S : Finset α, weight (1/16) S *
        (1 - spanSignal (fun i => A ω (shortInc {i})) u S)) ≤ (1/2:ℝ)^(16*t) := by
  let U := (univ : Finset (Finset α)).filter fun S => S.card ≤ 2*t
  let c (z : Ω × W) (S : Finset α) := kernelCost A S z + flag A S z
  let miss (z : Ω × W) (S : Finset α) :=
    1 - spanSignal (fun i => A z.1 (shortInc {i})) z.2 S
  let loss (z : Ω × W) := ∑ S, weight (1/16) S * miss z S
  have hw' : (Fintype.card W:ℝ) = (2:ℝ)^(128*t) := by exact_mod_cast hw
  have weights (S : Finset α) : 0 ≤ weight (1/16) S :=
    weight_nonneg (by norm_num) (by norm_num) _
  have small : uniformMean (fun z => ∑ S ∈ U, c z S) ≤ 1/4 := by
    rw [mean_sum]
    calc
      _ ≤ ∑ _S ∈ U, (1/(Fintype.card W:ℝ) + 1/(Fintype.card W:ℝ)) := by
        apply sum_le_sum
        intro S _
        dsimp only [c]
        rw [mean_add]
        exact add_le_add (mean_kernelCost A kernel S) (first A S).le
      _ = 2*(U.card:ℝ) / 2^(128*t) := by
        rw [sum_const,nsmul_eq_mul,hw']
        ring
      _ ≤ 1/4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
        have size : (U.card:ℝ) ≤ (2:ℝ)^(32*t) := small_sets hm
        calc
          _ ≤ 2^3 * (2:ℝ)^(32*t) := by linarith only [size]
          _ ≤ _ := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
  have missBound : uniformMean loss ≤ (1/2:ℝ)^(32*t) := by
    unfold loss
    rw [mean_sum]
    apply le_trans _ (positive_average hm)
    apply sum_le_sum
    intro S _
    have bound := miss_average A kernel S
    rw [hw'] at bound
    simp_rw [mul_comm (weight (1/16) S)]
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_right bound (weights S)
  have scaled : uniformMean loss * 2^(16*t) ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_right missBound (by positivity : 0 ≤ (2:ℝ)^(16*t))).trans
    rw [div_pow,one_pow,one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num),
      one_mul,show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let F (z : Ω × W) := (∑ S ∈ U, c z S) + loss z * 2^(16*t)
  have avg : uniformMean F < 1 := by
    unfold F
    rw [mean_add,mean_mul]
    exact (add_le_add small scaled).trans_lt (by norm_num)
  obtain ⟨z,hz⟩ := exists_small F avg
  unfold F at hz
  have kpos (S : Finset α) : 0 ≤ kernelCost A S z := by
    unfold kernelCost
    split
    · exact le_rfl
    · split <;> norm_num
  have fpos (S : Finset α) : 0 ≤ flag A S z := by unfold flag; split <;> norm_num
  have cpos (S) (_ : S ∈ U) : 0 ≤ c z S := add_nonneg (kpos S) (fpos S)
  have lpos : 0 ≤ loss z := by
    apply sum_nonneg
    intro S _
    apply mul_nonneg (weights S)
    unfold miss spanSignal
    split <;> norm_num
  have hc (S) (hs : S ∈ U) : kernelCost A S z + flag A S z < 1 :=
    (single_le_sum cpos hs).trans_lt
      ((le_add_of_nonneg_right (mul_nonneg lpos (by positivity))).trans_lt hz)
  have noHit (S) (hs : S ∈ U) : A z.1 (shortInc S) ≠ z.2 := by
    intro hit
    have e : flag A S z = 1 := if_pos hit
    exact (hc S hs).not_ge (e.symm.le.trans (le_add_of_nonneg_left (kpos S)))
  refine ⟨z.1,z.2,?_,?_,?_⟩
  · have no := noHit ∅ (by simp [U])
    have zero : shortInc (∅ : Finset α) = 0 := by funext i; simp [shortInc]
    rw [zero,map_zero] at no
    exact Ne.symm no
  · intro S ne hs
    have mem : S ∈ U := mem_filter.mpr ⟨mem_univ _,hs⟩
    refine ⟨?_,noHit S mem⟩
    intro hit
    have e : kernelCost A S z = 1 := by simp [kernelCost,ne.ne_empty,hit]
    exact (hc S mem).not_ge (e.symm.le.trans (le_add_of_nonneg_right (fpos S)))
  · change loss z ≤ _
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
    exact (le_add_of_nonneg_left (sum_nonneg cpos)).trans hz.le

#print axioms formula_pair

end
end SharpSpan.Dyadic
