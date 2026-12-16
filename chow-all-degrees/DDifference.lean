import DTailTarget
import DPoly

/-! Freezing one side of a cut multiplies each Walsh monomial by a scalar.
Only terms meeting the frozen side in exactly one coordinate can contribute
at the new top degree. -/
namespace Chow.Deg
noncomputable section
open Finset

namespace DifferenceProof
variable {ι : Type} [DecidableEq ι] {t : ℕ}

private theorem split_set (T H : Finset ι) : (T ∩ H) ∪ (T \ H) = T := by
  ext i
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

private theorem split_disjoint (T H : Finset ι) : Disjoint (T ∩ H) (T \ H) :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2

private theorem split_card (T H : Finset ι) :
    (T ∩ H).card + (T \ H).card = T.card := by
  rw [← card_union_of_disjoint (split_disjoint T H), split_set]

private theorem freeze (T H : Finset ι) (x y : Cube ι) :
    chi T (mix H x y) = chi (T ∩ H) x * chi (T \ H) y := by
  calc
    _ = ∏ i ∈ (T ∩ H) ∪ (T \ H), bit (mix H x y i) := by rw [split_set]; rfl
    _ = _ := by
      rw [prod_union (split_disjoint T H)]
      exact congrArg₂ (· * ·)
        (prod_congr rfl fun i hi => by rw [mix, if_pos (mem_inter.mp hi).2])
        (prod_congr rfl fun i hi => by rw [mix, if_neg (mem_sdiff.mp hi).2])

private theorem insert_parts {T S H : Finset ι} {i : ι} (hi : i ∈ H)
    (hd : Disjoint S H) (he : T = insert i S) : T ∩ H = {i} ∧ T \ H = S := by
  subst T
  have hn (j : ι) (hj : j ∈ S) : j ∉ H := disjoint_left.mp hd hj
  constructor
  · ext j
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hs => hn j hs h.2),
      fun e => ⟨Or.inl e, e.symm ▸ hi⟩⟩
  · ext j
    simp only [mem_sdiff, mem_insert]
    exact ⟨fun h => h.1.resolve_left (fun e => h.2 (e.symm ▸ hi)),
      fun h => ⟨Or.inr h, hn j h⟩⟩

variable [Fintype ι]

private theorem term_top (T H S : Finset ι) (ht : T.card ≤ t+1) (hs : S.card = t)
    (z : Cube ι × Cube ι) :
    diffCol (cut t H (mom (chi T))) z S =
      (chi (T ∩ H) z.1 - chi (T ∩ H) z.2) * (if T \ H = S then 1 else 0) := by
  by_cases h : T \ H = S ∧ (T ∩ H).Nonempty
  · have hc := split_card T H
    have hp := card_pos.mpr h.2
    rw [h.1, hs] at hc
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T ∩ H).card = 1 by omega)
    have hiH : i ∈ H := (mem_inter.mp (show i ∈ T ∩ H by simp [hi])).2
    have hd : Disjoint S H := by
      rw [← h.1]
      exact disjoint_left.mpr fun _ h' => (mem_sdiff.mp h').2
    have he := (split_set T H).symm
    rw [hi, h.1, singleton_union] at he
    rw [if_pos h.1, hi, mul_one, diffCol, sum_eq_single_of_mem i (mem_univ _)]
    · simp [cut, hiH, hs, hd, mom_chi, he, chi]
    · intro j _ hj
      unfold cut
      split
      · rename_i hcut
        have hne : T ≠ insert j S := by
          intro hT
          have hh := (insert_parts hcut.1 hcut.2.2 hT).1
          rw [hi, singleton_inj] at hh
          exact hj hh.symm
        rw [mom_chi, if_neg hne, zero_mul]
      · rw [zero_mul]
  · have hz : diffCol (cut t H (mom (chi T))) z S = 0 := by
      refine sum_eq_zero fun i _ => ?_
      unfold cut
      split
      · rename_i hcut
        have hne : T ≠ insert i S := by
          intro hT
          obtain ⟨h₁,h₂⟩ := insert_parts hcut.1 hcut.2.2 hT
          exact h ⟨h₂, by simp [h₁]⟩
        rw [mom_chi, if_neg hne, zero_mul]
      · rw [zero_mul]
    rw [hz]
    by_cases he : T \ H = S
    · have hnil := not_nonempty_iff_eq_empty.mp (fun hn => h ⟨he, hn⟩)
      simp [hnil, chi]
    · simp [he]

private theorem term_difference (T H : Finset ι) (ht : T.card ≤ t+1)
    (z : Cube ι × Cube ι) :
    let q := fun y => chi T (mix H z.1 y) - chi T (mix H z.2 y)
    Poly t q ∧ ∀ S : Finset ι, diffCol (cut t H (mom (chi T))) z S =
      if S.card = t then mom q S else 0 := by
  intro q
  have he : q = fun y => (chi (T ∩ H) z.1 - chi (T ∩ H) z.2) * chi (T \ H) y := by
    funext y
    simp only [q, freeze, sub_mul]
  rw [he]
  constructor
  · by_cases hn : (T ∩ H).Nonempty
    · have hp := card_pos.mpr hn
      have hc := split_card T H
      exact (Poly.term _ (show (T \ H).card ≤ t by omega)).scale _
    · have hnil := not_nonempty_iff_eq_empty.mp hn
      simpa [hnil, chi] using (Poly.zero (ι := ι) (d := t))
  · intro S
    by_cases hs : S.card = t
    · rw [if_pos hs, mom_scale, mom_chi]
      exact term_top T H S ht hs z
    · simp [hs, diffCol, cut]

private theorem col_add (p q : Cube ι → ℝ) (t : ℕ) (H S : Finset ι) (z : Cube ι × Cube ι) :
    diffCol (cut t H (mom fun x => p x + q x)) z S =
    diffCol (cut t H (mom p)) z S + diffCol (cut t H (mom q)) z S := by
  simp only [diffCol, cut, mom_add, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> ring

private theorem col_scale (p : Cube ι → ℝ) (a : ℝ) (t : ℕ) (H S : Finset ι)
    (z : Cube ι × Cube ι) :
    diffCol (cut t H (mom fun x => a * p x)) z S =
    a * diffCol (cut t H (mom p)) z S := by
  simp only [diffCol, cut, mom_scale, mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

end DifferenceProof

open DifferenceProof in
theorem difference : Difference := by
  intro ι _ _ t H p hp z
  dsimp only
  induction hp with
  | zero =>
    refine ⟨by simpa using (Poly.zero (ι := ι) (d := t)), fun S => ?_⟩
    simp [diffCol, cut, mom, avg]
  | term T ht => exact term_difference T H ht z
  | @add p q _ _ hp hq =>
    have he : (fun y => (p (mix H z.1 y) + q (mix H z.1 y)) -
        (p (mix H z.2 y) + q (mix H z.2 y))) =
        fun y => (p (mix H z.1 y) - p (mix H z.2 y)) +
                 (q (mix H z.1 y) - q (mix H z.2 y)) := by funext y; ring
    rw [he]
    refine ⟨hp.1.add hq.1, fun S => ?_⟩
    rw [col_add, hp.2, hq.2, mom_add]
    split <;> simp
  | @scale a p _ hp =>
    simp only [← mul_sub]
    refine ⟨hp.1.scale a, fun S => ?_⟩
    rw [col_scale, hp.2, mom_scale]
    split <;> simp

#print axioms Chow.Deg.difference

end
end Chow.Deg
