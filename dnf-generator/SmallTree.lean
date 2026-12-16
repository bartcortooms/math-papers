import SmallBase
import DLSwitch

/-! The sum of the Fourier ℓ₁ norms of *all* winners under a restriction.
At each batch choose the branch with the largest aggregate norm. The
switching encoding of this single path pays for all winners simultaneously.
-/

namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

namespace WinnerMass

private def coeff (R : Rules α m w) (r : Res α) (S : Finset α) (j : Fin m) :=
  walsh (fun x => if R.win (fill r x) = j then 1 else 0) S

private def mass (R : Rules α m w) (r : Res α) :=
  ∑ S : Finset α, ∑ j : Fin m, |coeff R r S j|

private theorem constant_mass (R : Rules α m w) (r : Res α) (h : batch R r = ∅) :
    mass R r = 1 := by
  have hit := next_constant R r h
  unfold mass
  rw [sum_eq_single (∅ : Finset α)]
  · have total := local_total _ _ _ (law_local (fun _ : α => 1/2) 0)
    rw [sum_eq_single (nextRule R r)]
    · simp only [coeff, walsh, hit, if_true, prod_empty, mul_one, total, abs_one]
    · intro j _ hj
      simp [coeff, walsh, hit, Ne.symm hj]
    · simp
  · intro S _ hs
    apply sum_eq_zero
    intro j _
    exact abs_eq_zero.mpr (degree_const R r _ hit (fun k => if k = j then 1 else 0)
      S (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)))
  · simp

private def flip (i : α) (S : Finset α) := if i ∈ S then S.erase i else insert i S

omit [Fintype α] in
private theorem flip_twice (i : α) : Function.Involutive (flip i) := by
  intro S
  by_cases hi : i ∈ S
  · simp [flip, hi, insert_erase hi]
  · simp [flip, hi]

omit [Fintype α] in
private theorem flip_sign (i : α) (S : Finset α) (x : Bits α) :
    ∏ k ∈ flip i S, sgn (x k) = sgn (x i) * ∏ k ∈ S, sgn (x k) := by
  by_cases hi : i ∈ S
  · rw [flip, if_pos hi, ← mul_prod_erase S (fun k => sgn (x k)) hi, ← mul_assoc]
    cases hxi : x i <;> simp [sgn]
  · rw [flip, if_neg hi, prod_insert hi]

private theorem split_coeff (R : Rules α m w) (r : Res α) (i : α)
    (hi : r i = none) (S : Finset α) (j : Fin m) :
    2 * |coeff R r S j| ≤
      (|coeff R (override r {i} (fun _ => false)) S j| +
       |coeff R (override r {i} (fun _ => true)) S j|) +
      (|coeff R (override r {i} (fun _ => false)) (flip i S) j| +
       |coeff R (override r {i} (fun _ => true)) (flip i S) j|) := by
  have hf (x : Bits α) : fill r x = fill (override r {i} (fun _ => x i)) x := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [fill, override, hi]
    · simp [fill, override, hk]
  let g (b : Bool) (x : Bits α) : ℝ :=
    if R.win (fill (override r {i} (fun _ => b)) x) = j then 1 else 0
  have e : 2 * coeff R r S j = (walsh (g false) S + walsh (g true) S) +
      (walsh (g true) (flip i S) - walsh (g false) (flip i S)) := by
    unfold coeff walsh
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [flip_sign i S x, hf x]
    change 2 * (_ * (g (x i) x * _)) = _
    cases x i <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, e]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
  rw [add_comm]
  exact abs_sub _ _

private theorem one (R : Rules α m w) (r : Res α) (i : α)
    (hi : r i = none) (B : ℝ)
    (h : ∀ b, mass R (override r {i} (fun _ => b)) ≤ B) :
    mass R r ≤ 2 * B := by
  let F (b : Bool) := coeff R (override r {i} (fun _ => b))
  let T (S : Finset α) := ∑ j, (|F false S j| + |F true S j|)
  have bound : (∑ S, T S) ≤ 2 * B := by
    simp only [T, sum_add_distrib, two_mul]
    exact add_le_add (h false) (h true)
  have hstep : 2 * mass R r ≤ ∑ S, (T S + T (flip i S)) := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro S _
    unfold T
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => split_coeff R r i hi S j
  rw [sum_add_distrib, (flip_twice i).bijective.sum_comp T] at hstep
  linarith only [hstep, bound]

private theorem many (R : Rules α m w) (r : Res α) (A : Finset α)
    (hA : ∀ i ∈ A, r i = none) (B : ℝ)
    (h : ∀ x : Bits α, mass R (override r A x) ≤ B) :
    mass R r ≤ 2^A.card * B := by
  induction A using Finset.induction_on generalizing r with
  | empty => simpa [override] using h (fun _ => false)
  | @insert i A hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    apply one R r i (hA i (mem_insert_self _ _))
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

private def stars (r : Res α) := univ.filter fun i => r i = none

private theorem fewer (R : Rules α m w) (r : Res α) (x : Bits α)
    (h : (batch R r).Nonempty) :
    (stars (override r (batch R r) x)).card < (stars r).card := by
  apply card_lt_card
  constructor
  · intro i hi
    have e := (mem_filter.mp hi).2
    by_cases hm : i ∈ batch R r
    · simp [override, hm] at e
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [override, hm] using e⟩
  · obtain ⟨i,hi⟩ := h
    intro hs
    have e := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,batch_none R r i hi⟩))).2
    simp [override, hi] at e

private theorem encode (R : Rules α m w) (hw : 1 ≤ w) (r : Res α) :
    ∃ e t, Switch.Enc R hw r e t ∧ mass R r ≤ 2^t.length := by
  by_cases hn : (batch R r).Nonempty
  · obtain ⟨x, _, hx⟩ := exists_max_image univ
      (fun x => mass R (override r (batch R r) x)) univ_nonempty
    obtain ⟨e, t, he, ht⟩ := encode R hw (override r (batch R r) x)
    refine ⟨_, _, Switch.Enc.step x hn he, ?_⟩
    rw [List.length_append, Switch.frame_length, Switch.rec_length, pow_add]
    exact many R r _ (batch_none R r) _ (fun y => (hx y (mem_univ y)).trans ht)
  · refine ⟨r, [], Switch.Enc.done r, ?_⟩
    rw [constant_mass R r (not_nonempty_iff_eq_empty.mp hn), List.length_nil, pow_zero]
termination_by (stars r).card
decreasing_by exact fewer R r _ hn

end WinnerMass
open WinnerMass

/-- Averaged over the fair switching restriction, the full Fourier ℓ₁
mass of the winner vector is at most two, regardless of the list length. -/
theorem tree_l1 (R : Rules α m w) (hw : 1 ≤ w) :
    (∑ r : Res α, rlaw (1/(128*(w:ℝ))) fair r * ∑ S : Finset α, ∑ j : Fin m,
      |walsh (fun x => if R.win (fill r x) = j then 1 else 0) S|) ≤ 2 := by
  have hp : ∀ i : α, 0 < fair i ∧ fair i < 1 := by intro i; norm_num [fair]
  let E := fun r => (encode R hw r).choose
  let code := fun r => (encode R hw r).choose_spec.choose
  have henc (r : Res α) : Switch.Enc R hw r (E r) (code r) :=
    (encode R hw r).choose_spec.choose_spec.1
  refine le_trans ?_ (aggregate hw fair hp E code (fun r => (code r).length)
    (fun _ => rfl) ?_ ?_)
  · exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
      (encode R hw r).choose_spec.choose_spec.2 (rlaw_nonneg hw fair hp r)
  · intro r s he ht
    exact (henc r).unique (henc s) he ht
  · intro r
    obtain ⟨S,hc,hS,hO⟩ := (henc r).starSet
    dsimp only
    rw [← hc]
    exact rlaw_le_fixed hw fair hp r (E r) S hS hO

#print axioms tree_l1
end
end DL
