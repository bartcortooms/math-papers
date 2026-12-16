import SharpBase

/-! Hadamard's inequality from finite orthogonalization of the rows. -/
namespace Chow.Sharp
noncomputable section
open Finset Matrix
open scoped Matrix

namespace HadamardProof
variable {β : Type} [Fintype β]

private theorem dot_nonneg (v : β → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/- A zero pivot already has the desired orthogonality. -/
private theorem projection (v u : β → ℝ) :
    ∃ c : ℝ, (v + c • u) ⬝ᵥ u = 0 ∧
      (v + c • u) ⬝ᵥ (v + c • u) ≤ v ⬝ᵥ v := by
  by_cases hu : u ⬝ᵥ u = 0
  · have hu₀ : u = 0 := by
      have h := (sum_eq_zero_iff_of_nonneg
        (s := univ) (fun i _ => mul_self_nonneg (u i))).mp hu
      exact funext fun i => mul_self_eq_zero.mp (h i (mem_univ i))
    exact ⟨0, by simp [hu₀], by simp⟩
  let c := -(v ⬝ᵥ u) / (u ⬝ᵥ u)
  have h : (v + c • u) ⬝ᵥ u = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hu, add_neg_cancel]
  refine ⟨c, h, ?_⟩
  have he : v ⬝ᵥ u = -(c * (u ⬝ᵥ u)) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [dotProduct_add, dotProduct_smul, h, smul_zero, add_zero, add_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_comm u v, he, mul_neg, ← mul_assoc, ← sq]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (dot_nonneg _)))

variable [DecidableEq β] {ι : Type} [Fintype ι]

private def orthogonal (A : Matrix β ι ℝ) (s : Finset β) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ⬝ᵥ A j = 0

/- Orthogonalize one row against an already orthogonal family of other rows. -/
private theorem one_row (A : Matrix β ι ℝ) (s : Finset β) (k : β)
    (hk : k ∉ s) (ho : orthogonal A s) :
    ∃ v : ι → ℝ, (∀ D : Matrix ι β ℝ, (A.updateRow k v * D).det = (A * D).det) ∧
      v ⬝ᵥ v ≤ A k ⬝ᵥ A k ∧
      ∀ i ∈ s, v ⬝ᵥ A i = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A k, fun _ => by rw [updateRow_eq_self], le_rfl, by simp⟩
  | @insert j s hj ih =>
    have hjk : j ≠ k := fun h => hk (h ▸ mem_insert_self j s)
    have hs : orthogonal A s := fun i hi l hl =>
      ho i (mem_insert_of_mem hi) l (mem_insert_of_mem hl)
    obtain ⟨v, hd, hv, he⟩ := ih (fun h => hk (mem_insert_of_mem h)) hs
    obtain ⟨c, hc, hcv⟩ := projection v (A j)
    refine ⟨v + c • A j, ?_, hcv.trans hv, ?_⟩
    · intro D
      rw [updateRow_mul, add_vecMul, smul_vecMul, ← mul_apply_eq_vecMul,
        det_updateRow_add, det_updateRow_smul, det_updateRow_eq_zero hjk,
        mul_zero, add_zero, ← updateRow_mul, hd]
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hc
      · have hji := ho j (mem_insert_self _ _) i (mem_insert_of_mem hi)
          (fun h => hj (h.symm ▸ hi))
        rw [add_dotProduct, he i hi, smul_dotProduct, hji, smul_zero, add_zero]

private theorem all_rows (A : Matrix β ι ℝ) (s : Finset β) :
    ∃ B : Matrix β ι ℝ, (∀ D : Matrix ι β ℝ, (B * D).det = (A * D).det) ∧
      (∀ i, B i ⬝ᵥ B i ≤ A i ⬝ᵥ A i) ∧
      orthogonal B s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, fun _ => rfl, fun _ => le_rfl, by simp [orthogonal]⟩
  | @insert k s hk ih =>
    obtain ⟨B, hd, hb, ho⟩ := ih
    obtain ⟨v, hv, he, hp⟩ := one_row B s k hk ho
    refine ⟨B.updateRow k v, fun D => (hv D).trans (hd D), ?_, ?_⟩
    · intro i
      by_cases h : i = k
      · subst i
        rw [updateRow_self]
        exact he.trans (hb k)
      · rw [updateRow_ne h]
        exact hb i
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | his
      · rw [updateRow_self, updateRow_ne hij.symm]
        exact hp j ((mem_insert.mp hj).resolve_left hij.symm)
      have hik : i ≠ k := fun h => hk (h ▸ his)
      rw [updateRow_ne hik]
      rcases mem_insert.mp hj with rfl | hjs
      · rw [updateRow_self, dotProduct_comm]
        exact hp i his
      · rw [updateRow_ne (show j ≠ k from fun h => hk (h ▸ hjs))]
        exact ho i his j hjs hij

end HadamardProof

open HadamardProof in
theorem gram_hadamard {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix ι β ℝ) : vol A ≤ ∏ j, ∑ i, (A i j)^2 := by
  obtain ⟨B, hd, hb, ho⟩ := all_rows Aᵀ univ
  have gram : B * Bᵀ = diagonal (fun i => B i ⬝ᵥ B i) := by
    ext i j
    change B i ⬝ᵥ B j = _
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ h, ho i (mem_univ i) j (mem_univ j) h]
  calc
    vol A = (B * Bᵀ).det := by
      rw [vol, ← hd A, ← det_transpose (B * A), transpose_mul, hd]
    _ = ∏ i, B i ⬝ᵥ B i := by rw [gram, det_diagonal]
    _ ≤ ∏ i, Aᵀ i ⬝ᵥ Aᵀ i := prod_le_prod (fun _ _ => dot_nonneg _) fun i _ => hb i
    _ = _ := by simp only [dotProduct, transpose_apply, sq]

theorem hadamard : Hadamard := by
  intro β _ _ A
  simpa only [vol, det_mul, det_transpose, transpose_apply, sq] using gram_hadamard Aᵀ

#print axioms Chow.Sharp.gram_hadamard
#print axioms Chow.Sharp.hadamard
end
end Chow.Sharp
