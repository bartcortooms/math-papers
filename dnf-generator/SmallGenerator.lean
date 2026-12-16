import ExpectedGenerator
import SmallSampler
import Mathlib.Algebra.BigOperators.Field

/-! Push forward the uniform seed law. The parity bound holds for every
nonempty support, so in particular it applies through the required order. -/

namespace SmallBias
open Finset
noncomputable section

private def outputMass {K : Type} [Fintype K] {n : ℕ}
    (g : K → K → Fin n → Bool) (x : Fin n → Bool) : ℝ :=
  (∑ u : K, ∑ v : K, if g u v = x then (1:ℝ) else 0) / (Fintype.card K : ℝ)^2

private theorem push {K : Type} [Fintype K] {n : ℕ} (g : K → K → Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    (∑ x, outputMass g x * f x) = (∑ u : K, ∑ v : K, f (g u v)) / (Fintype.card K : ℝ)^2 := by
  simp only [outputMass, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem with_sampler (hf : ArbitraryDNF) : Generator := by
  intro K _ _ _ ψ ha hn n s w d vars val t hw hd ht h1 hsize
  let g (u v : K) (i : Fin n) := decide (ψ (v * u ^ i.val) = 1)
  let event := fun x : Fin n → Bool => ∃ j, ∀ i ∈ vars j, x i = val j i
  obtain ⟨hsgn, hb⟩ := Sampler.full_bias K ψ ha hn
  have hg (u v : K) (i : Fin n) : (if g u v i then (1:ℝ) else -1) = ψ (v * u ^ i.val) := by
    rcases hsgn (v * u ^ i.val) with h | h <;> norm_num [g, h]
  have hnn (x : Fin n → Bool) : 0 ≤ outputMass g x := by
    unfold outputMass
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (sq_nonneg _)
    split <;> norm_num
  have hm : (∑ x, outputMass g x) = 1 := by
    have h := push g (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h
    rw [h, ← sq, div_self (by positivity)]
  have hp : Bias (outputMass g) (2*d+2*w) t := by
    intro S hS _
    rw [push g (fun x => ∏ i ∈ S, (if x i then (1:ℝ) else -1))]
    simp_rw [hg]
    exact (hb n S hS).trans hsize
  have cmp := hf n s w d vars val (outputMass g) t hw hd hnn hm ht h1 hp
  have eq := push g (fun x => if event x then (1:ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at eq
  change |(∑ x, if event x then outputMass g x else 0) - _| ≤ _ at cmp
  rw [eq] at cmp
  exact cmp

#print axioms with_sampler
end
end SmallBias
