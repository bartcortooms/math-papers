import DLTreeCore

/-! Walsh degree of a constant winner and of a tree querying a batch. -/

namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

theorem degree_const (R : Rules α m w) (r : Res α) (j : Fin m)
    (h : ∀ x, R.win (fill r x) = j) : GoodDegree R r 0 := by
  intro f S hS
  obtain ⟨i, hi⟩ := card_pos.mp hS
  let g (k : α) (b : Bool) := if k ∈ S then sgn b else 1
  let u (k : α) (b : Bool) := bm (1/2) b * g k b
  have ext (x : Bits α) :
      ∏ k ∈ S, sgn (x k) = ∏ k, g k (x k) := by
    rw [← prod_subset (subset_univ S) (fun k _ hk => by simp [g, hk])]
    exact prod_congr rfl fun k hk => by simp [g, hk]
  have zero : ∑ b, u i b = 0 := by norm_num [u, g, hi, Fintype.sum_bool, bm, sgn]
  calc
    _ = (∑ x : Bits α, ∏ k, u k (x k)) * f j := by
      unfold walsh
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      simp only [u, prod_mul_distrib, h, ext, law]
      ring
    _ = 0 := by
      rw [← Fintype.prod_sum (κ := fun _ : α => Bool) u,
        prod_eq_zero (mem_univ i) zero, zero_mul]

omit [Fintype α] in
/-- Multiplication by the sign of one bit toggles its Walsh coordinate. -/
private theorem toggle (S : Finset α) (i : α) :
    ∃ B : Finset α, S.card ≤ B.card + 1 ∧
      ∀ x : Bits α, ∏ k ∈ B, sgn (x k) = sgn (x i) * ∏ k ∈ S, sgn (x k) := by
  by_cases hi : i ∈ S
  · refine ⟨S.erase i, ?_, ?_⟩
    · rw [card_erase_of_mem hi]
      omega
    · intro x
      rw [← mul_prod_erase S (fun k => sgn (x k)) hi, ← mul_assoc]
      cases hxi : x i <;> simp [sgn]
  · refine ⟨insert i S, ?_, ?_⟩
    · rw [card_insert_of_notMem hi]
      omega
    · intro x
      exact prod_insert hi

private theorem degree_one (R : Rules α m w) (r : Res α) (i : α) (l : ℕ)
    (hi : r i = none)
    (h : ∀ b, GoodDegree R (override r {i} (fun _ => b)) l) :
    GoodDegree R r (l+1) := by
  intro f S hS
  obtain ⟨B,hB,eB⟩ := toggle S i
  have hf (x : Bits α) : fill r x = fill (override r {i} (fun _ => x i)) x := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [fill, override, hi]
    · simp [fill, override, hk]
  let g (b : Bool) (x : Bits α) := f (R.win (fill (override r {i} (fun _ => b)) x))
  have hj : 2 * walsh (fun x => f (R.win (fill r x))) S =
      walsh (g false) S + walsh (g true) S - walsh (g false) B + walsh (g true) B := by
    unfold walsh
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [eB x, hf x]
    change 2 * (_ * (g (x i) x * _)) = _
    cases x i <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> ring
  have h₁ (b : Bool) : walsh (g b) S = 0 := h b f S (by omega)
  have h₂ (b : Bool) : walsh (g b) B = 0 := h b f B (by omega)
  rw [h₁, h₁, h₂, h₂] at hj
  linarith only [hj]

/-- Querying all the free coordinates in A adds at most |A| to degree. -/
theorem degree_batch (R : Rules α m w) (r : Res α) (A : Finset α) (l : ℕ)
    (hA : ∀ i ∈ A, r i = none)
    (h : ∀ x : Bits α, GoodDegree R (override r A x) l) :
    GoodDegree R r (A.card+l) := by
  induction A using Finset.induction_on generalizing r with
  | empty => simpa [override] using h (fun _ => false)
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_right_comm]
    apply degree_one R r i _ (hA i (mem_insert_self _ _))
    intro b
    apply ih
    · intro k hk
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hi
      simp [override, hki, hA k (mem_insert_of_mem hk)]
    · intro x
      have e : override (override r {i} (fun _ => b)) A x =
          override r (insert i A) (Function.update x i b) := by
        funext k
        by_cases hki : k = i
        · subst k
          simp [override, hi]
        · simp [override, hki]
      rw [e]
      exact h _

end
end DL
