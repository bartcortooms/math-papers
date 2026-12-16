import DLBase

/-! Small-set pattern probabilities imply factorization of all products of
one-coordinate test functions. -/
namespace DL
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

theorem local_of_patterns (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ)
    (h : ∀ (s : Finset α), s.card ≤ k → ∀ v : Bits α,
      (∑ x, if ∀ i ∈ s, x i = v i then P x else 0) =
        ∏ i ∈ s, (if v i then p i else 1-p i)) :
    Local P p k := by
  intro s hs u
  let ext (y : s → Bool) : Bits α := fun i => if hi : i ∈ s then y ⟨i,hi⟩ else false
  let proj (x : Bits α) : s → Bool := fun i => x i
  have he (y : s → Bool) (x : Bits α) : (∀ i ∈ s, x i = ext y i) ↔ proj x = y := by
    constructor
    · intro ha
      funext i
      simpa [proj, ext, i.property] using ha i i.property
    · intro ha i hi
      simpa [proj, ext, hi] using congrFun ha ⟨i,hi⟩
  have pattern (y : s → Bool) :
      (∑ x, if proj x = y then P x else 0) = ∏ i : s, bm (p i) (y i) := by
    have hu := h s hs (ext y)
    rw [← prod_coe_sort] at hu
    simpa only [he, ext, dif_pos (Subtype.property _), bm] using hu
  let v (i : s) (b : Bool) := bm (p i) b * u i b
  calc
    _ = ∑ y : s → Bool, (∑ x, if proj x = y then P x else 0) * ∏ i : s, u i (y i) := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← prod_coe_sort]
      simp [ite_mul, proj]
    _ = ∑ y : s → Bool, ∏ i : s, v i (y i) := by
      simp only [pattern, v, prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : s => Bool) v, ← prod_coe_sort s]
      apply prod_congr rfl
      intro i _
      simp [v, bm, add_comm]

end DL
