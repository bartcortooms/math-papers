import HardSpan

/-!
For a fixed set of enabled columns, count all of its subsets mapping
to an independent uniform target. A miss forces this count to vanish,
so its variance controls the average miss probability.
-/
namespace SharpSpan.Dyadic
open Finset ShortCount
noncomputable section
open scoped Classical

theorem miss_average {Ω α W : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W)
    (kernel : ShortCount.KernelLaw A) (S : Finset α) :
    uniformMean (fun z : Ω × W =>
      1 - spanSignal (fun i => A z.1 (shortInc {i})) z.2 S) ≤
      (Fintype.card W:ℝ) / 2^S.card := by
  let B := S.powerset
  let μ := (B.card:ℝ) * (1/(Fintype.card W:ℝ))
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have eq : μ = (2:ℝ)^S.card / (Fintype.card W:ℝ) := by
    simp [μ,B,card_powerset,mul_one_div]
  have hp : 0 < μ := by rw [eq]; positivity
  obtain ⟨he,hqs⟩ := moments A kernel B
  have variance : uniformMean (fun z => (count A B z - μ)^2) ≤ μ := by
    have iden (z) : (count A B z - μ)^2 =
        (count A B z)^2 - count A B z * (2*μ) + μ^2 := by ring
    simp_rw [iden]
    rw [mean_add, mean_sub, mean_mul, mean_const, he]
    dsimp [μ]
    linarith only [hqs]
  let miss (z : Ω × W) := 1 - spanSignal (fun i => A z.1 (shortInc {i})) z.2 S
  have point (z) : miss z * μ^2 ≤ (count A B z - μ)^2 := by
    unfold miss spanSignal
    split
    · rw [sub_self,zero_mul]
      exact sq_nonneg _
    · rename_i no
      have zero : count A B z = 0 := by
        apply sum_eq_zero
        intro T hT
        refine if_neg ?_
        intro hit
        apply no
        have sub : (T : Set α) ⊆ (S : Set α) := mem_powerset.mp hT
        exact Submodule.span_mono (Set.image_mono sub) (shortInc_span (A z.1) T hit)
      simp [zero]
  change uniformMean miss ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < μ^2)
  rw [← mean_mul]
  have le : uniformMean (fun z => miss z * μ^2) ≤
      uniformMean (fun z => (count A B z - μ)^2) :=
    div_le_div_of_nonneg_right (sum_le_sum (fun z _ => point z)) (by positivity)
  refine le.trans (variance.trans ?_)
  rw [eq]
  exact le_of_eq (by field_simp)

#print axioms miss_average

end
end SharpSpan.Dyadic
