import QStageTarget
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

/-! Integer interpolation in bounded columns. This finite form of the
Cramer argument in "Integer interpolation on the head" of
`../chow-hierarchy/simultaneous.tex` allows a nonzero residual on the
rows to be annihilated. -/

namespace Chow.Q
noncomputable section
open Finset Matrix
open scoped Matrix Classical

variable {α : Type} [Fintype α] [DecidableEq α]

namespace IsolRows

omit [Fintype α] in
private theorem update_bound (M : Matrix α α ℤ) (i : α) (y : α → ℤ)
    (b : α → ℝ) (hM : ∀ j k, |(M j k:ℝ)| ≤ b k) (hy : ∀ k, |(y k:ℝ)| ≤ b k) :
    ∀ j k, |((M.updateRow i y) j k:ℝ)| ≤ b k := by
  intro j k
  by_cases h : j = i
  · subst j
    rw [updateRow_self]
    exact hy k
  · rw [updateRow_ne h]
    exact hM j k

/-- Fill as many rows as possible from E, with the remaining rows still
subject to the same column bounds. -/
private theorem stack (E : Finset (α → ℤ)) (b : α → ℝ)
    (hb : ∀ j, 1 ≤ b j) (hE : ∀ z ∈ E, ∀ j, |(z j:ℝ)| ≤ b j) :
    ∃ (M : Matrix α α ℤ) (S : Finset α),
      M.det ≠ 0 ∧ (∀ j k, |(M j k:ℝ)| ≤ b k) ∧ (∀ i ∈ S, M i ∈ E) ∧
      ∀ i ∉ S, ∀ y ∈ E, (M.updateRow i y).det = 0 := by
  let good (S : Finset α) := ∃ M : Matrix α α ℤ,
    M.det ≠ 0 ∧ (∀ i j, |(M i j:ℝ)| ≤ b j) ∧ ∀ i ∈ S, M i ∈ E
  let P := univ.filter good
  have hp (S) : S ∈ P ↔ good S := by simp [P]
  have h0 : (∅ : Finset α) ∈ P := by
    refine (hp _).mpr ⟨1, by simp, ?_, by simp⟩
    intro i j
    rw [one_apply]
    split
    · simpa using hb j
    · simpa using (zero_le_one.trans (hb j))
  obtain ⟨S, hS, hmax⟩ := exists_max_image P Finset.card ⟨∅, h0⟩
  obtain ⟨M, hM, hm, hs⟩ := (hp S).mp hS
  refine ⟨M, S, hM, hm, hs, ?_⟩
  intro i hi y hy
  by_contra hn
  have hiS : insert i S ∈ P := by
    refine (hp _).mpr ⟨M.updateRow i y, hn, update_bound M i y b hm (hE y hy), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [updateRow_self]
    · rw [updateRow_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hs j hj
  have h := hmax _ hiS
  rw [card_insert_of_notMem hi] at h
  omega

private theorem det_bound (M : Matrix α α ℤ) (b : α → ℝ)
    (hM : ∀ i j, |(M i j:ℝ)| ≤ b j) :
    |(M.det:ℝ)| ≤ (Fintype.card α).factorial * ∏ j, b j := by
  rw [Int.cast_det, det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm α, ∏ j, b j := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hM (σ j) j
    _ = _ := by simp [Fintype.card_perm]

private theorem weighted_eval (M : Matrix α α ℤ) (x : α → ℤ) (v : α → ℝ) :
    ∑ i, (Mᵀ.cramer x i:ℝ) * (∑ j, (M i j:ℝ) * v j) =
      (M.det:ℝ) * ∑ j, (x j:ℝ) * v j := by
  have hc (j) : ∑ i, Mᵀ.cramer x i * M i j = M.det * x j := by
    have h := congrFun (mulVec_cramer Mᵀ x) j
    rw [det_transpose, Pi.smul_apply, smul_eq_mul] at h
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans h
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, ← Int.cast_mul, ← hc, Int.cast_sum]
  simp only [Int.cast_mul]

end IsolRows

open IsolRows in
/-- If an integer target has a sufficiently larger score than the rows
in E, one bounded integer functional separates it from those rows exactly. -/
theorem isolate_rows (E : Finset (α → ℤ)) (x : α → ℤ) (b v : α → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ j, 1 ≤ b j)
    (hE : ∀ z ∈ E, ∀ j, |(z j:ℝ)| ≤ b j) (hx : ∀ j, |(x j:ℝ)| ≤ b j)
    (he : ∀ z ∈ E, |∑ j, (z j:ℝ) * v j| ≤ R)
    (ht : (Fintype.card α:ℝ) * ((Fintype.card α).factorial * ∏ j, b j) * R <
      |∑ j, (x j:ℝ) * v j|) :
    ∃ c : α → ℤ, (∀ j, |(c j:ℝ)| ≤ (Fintype.card α).factorial * ∏ j, b j) ∧
      c ⬝ᵥ x ≠ 0 ∧ ∀ z ∈ E, c ⬝ᵥ z = 0 := by
  obtain ⟨M, S, hM, hm, hs, hz⟩ := stack E b hb hE
  let B : ℝ := (Fintype.card α).factorial * ∏ j, b j
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (prod_nonneg fun j _ => zero_le_one.trans (hb j))
  have hi : ∃ i ∉ S, Mᵀ.cramer x i ≠ 0 := by
    by_contra! h
    apply ht.not_ge
    have hd : (1:ℝ) ≤ |(M.det:ℝ)| := by
      have := abs_pos.mpr hM
      exact_mod_cast (show (1:ℤ) ≤ |M.det| by omega)
    calc
      _ ≤ |(M.det:ℝ)| * |∑ j, (x j:ℝ) * v j| := le_mul_of_one_le_left (abs_nonneg _) hd
      _ = |∑ i, (Mᵀ.cramer x i:ℝ) * (∑ j, (M i j:ℝ) * v j)| := by
        rw [← abs_mul, weighted_eval]
      _ ≤ ∑ _i : α, B * R := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        by_cases hi : i ∈ S
        · rw [abs_mul, cramer_transpose_apply]
          exact mul_le_mul (det_bound _ b (update_bound M i x b hm hx))
            (he _ (hs i hi)) (abs_nonneg _) hB
        · rw [h i hi, Int.cast_zero, zero_mul, abs_zero]
          exact mul_nonneg hB hR
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  obtain ⟨i, hi, hne⟩ := hi
  refine ⟨Mᵀ.adjugate i, ?_, ?_, ?_⟩
  · intro j
    rw [← adjugate_transpose, transpose_apply, adjugate_apply]
    apply det_bound _ b (update_bound M i _ b hm _)
    intro k
    rw [Pi.single_apply]
    split
    · simpa using hb k
    · simpa using (zero_le_one.trans (hb k))
  · rw [cramer_eq_adjugate_mulVec] at hne
    exact hne
  · intro z hz'
    change (Mᵀ.adjugate *ᵥ z) i = 0
    rw [← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact hz i hi z hz'

end
end Chow.Q
