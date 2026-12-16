import QStageTarget
import Mathlib.Data.Finset.Max

/-! A common conditional threshold for the selected rows. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma avg_unit (w : Cube κ → ℝ) (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1) :
    0 ≤ avg w ∧ avg w ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card (Cube κ) := by positivity
  refine ⟨div_nonneg (sum_nonneg fun y _ => (hw y).1) hn.le, ?_⟩
  rw [avg, div_le_iff₀ hn, one_mul]
  simpa using sum_le_sum (s := univ) (fun y _ => (hw y).2)

/-- Take the first attained value whose closed lower tail has mass at least
the requested dyadic fraction. Ties are retained in the upper tail. -/
private theorem row_quantile (p : Cube κ → ℝ) (D : ℕ) :
    ∃ r : ℝ, err D ≤ prob (fun x => p x ≤ r) ∧ prob (fun x => p x < r) ≤ err D := by
  let A := univ.filter (fun y => err D ≤ prob (fun x => p x ≤ p y))
  have hA : A.Nonempty := by
    obtain ⟨y, _, hmax⟩ := exists_max_image univ p univ_nonempty
    have hu : (fun x => p x ≤ p y) = (fun _ => True) :=
      funext fun x => propext (iff_true_intro (hmax x (mem_univ _)))
    have hc : (Fintype.card (Cube κ) : ℝ) ≠ 0 := by positivity
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hu]
    have he : err D ≤ 1 := by
      rw [err, div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by norm_num)
    simpa [prob, avg, hc] using he
  obtain ⟨y, hy, hmin⟩ := exists_min_image A p hA
  refine ⟨p y, (mem_filter.mp hy).2, ?_⟩
  let B := univ.filter (fun x => p x < p y)
  by_cases hb : B.Nonempty
  · obtain ⟨z, hz, hmax⟩ := exists_max_image B p hb
    have hzy := (mem_filter.mp hz).2
    have same : (fun x => p x < p y) = (fun x => p x ≤ p z) := by
      funext x
      exact propext ⟨fun h => hmax x (mem_filter.mpr ⟨mem_univ _, h⟩),
        fun h => lt_of_le_of_lt h hzy⟩
    rw [same]
    exact le_of_not_ge (fun h => hzy.not_ge (hmin z (mem_filter.mpr ⟨mem_univ _, h⟩)))
  · have empty : (fun x => p x < p y) = (fun _ => False) := by
      funext x
      exact propext (iff_false_intro (fun h => hb ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    rw [empty]
    simpa [prob, avg] using (show 0 ≤ err D by unfold err; positivity)

private lemma closed_mono (p : Cube κ → ℝ) {a b : ℝ} (h : a ≤ b) :
    prob (fun y => p y ≤ a) ≤ prob (fun y => p y ≤ b) := by
  unfold prob avg
  refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) (by positivity)
  by_cases hy : p y ≤ a
  · simp [hy, hy.trans h]
  · rw [if_neg hy]
    split <;> norm_num

private lemma row_high (p w : Cube κ → ℝ) (D : ℕ) (t : ℝ)
    (hw : ∀ y, w y ≤ 1) (hm : 2 * err D ≤ avg w)
    (hq : prob (fun y => p y < t) ≤ err D) :
    err D ≤ avg (fun y => if t ≤ p y then w y else 0) := by
  have h : avg w ≤ avg (fun y => if t ≤ p y then w y else 0) +
      prob (fun y => p y < t) := by
    unfold prob avg
    rw [← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) (by positivity)
    rcases lt_or_ge (p y) t with hy | hy
    · simpa [hy, hy.not_ge] using hw y
    · simp [hy, hy.not_gt]
  linarith only [hm, hq, h]

private lemma err_decreasing {m n : ℕ} (h : m ≤ n) : err n ≤ err m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma level_big {L : ℕ} (s : ℕ) (hL : 1000 ≤ L) :
    2^(800*L) ≤ level L s ∧ L ≤ level L s := by
  have hc : 0 < cost L := by
    unfold cost
    exact Nat.mul_pos (by omega) (by omega)
  have h : 2^(800*L) ≤ level L s := by
    unfold level
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 800*L ≤ 100000*L by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨h, (Nat.lt_two_pow_self (n := L)).le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega : L ≤ 800*L)).trans h)⟩

private lemma head_mass (f : Cube ι → ℝ) (x : Cube ι) (D : ℕ)
    (hf : ∀ z, 0 ≤ f z) (hx : err D ≤ f x) :
    err (D + Fintype.card ι) ≤ avg f := by
  have hc : Fintype.card (Cube ι) = 2^Fintype.card ι := by
    simp [Cube]
  calc
    _ = err D / (Fintype.card (Cube ι) : ℝ) := by
      rw [err, err, hc, div_div, pow_add, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := div_le_div_of_nonneg_right
      (hx.trans (single_le_sum (f := f) (fun i _ => hf i) (mem_univ x))) (by positivity)

theorem choose : SelectSpan → Choose := by
  intro select ι κ _ _ _ _ L P w hL hdim hw hm _hne hhigh
  obtain ⟨s, S, D, hsel, hrow, hout⟩ :=
    select ι L (fun x => avg (w x)) hL hdim (fun x => avg_unit _ (hw x)) hm
  have quant (x) := row_quantile (fun y => |P x y|) (D x)
  let q := fun x => Classical.choose (quant x)
  have hq (x) : err (D x) ≤ prob (fun y => |P x y| ≤ q x) ∧
      prob (fun y => |P x y| < q x) ≤ err (D x) := Classical.choose_spec (quant x)
  obtain ⟨t, ht, hmax⟩ := exists_max_image (insert 1 (S.image q)) id
    (insert_nonempty _ _)
  refine ⟨s, S, D, t, hsel, hmax 1 (mem_insert_self _ _), ?_, hout, ?_⟩
  · intro x hx
    exact (hq x).1.trans (closed_mono _ (hmax _ (mem_insert_of_mem (mem_image_of_mem q hx))))
  obtain ⟨hlev, hlev'⟩ := level_big s hL
  rcases mem_insert.mp ht with h | h
  · subst t
    exact (err_decreasing (show L ≤ 8 * level L s by omega)).trans hhigh
  obtain ⟨x, hx, rfl⟩ := mem_image.mp h
  have hd : D x ≤ 4 * level L s :=
    (single_le_sum (f := D) (fun _ _ => Nat.zero_le _) hx).trans hsel.total
  have hi : Fintype.card ι ≤ level L s := hdim.trans hlev
  have he : D x + Fintype.card ι ≤ 8 * level L s := by omega
  refine (err_decreasing he).trans (head_mass
    (fun z => avg (fun y => if q x ≤ |P z y| then w z y else 0)) x (D x) ?_ ?_)
  · intro z
    apply (avg_unit _ ?_).1
    intro y
    split
    · exact hw _ _
    · norm_num
  · exact row_high (fun y => |P x y|) (w x) (D x) (q x) (fun y => (hw x y).2)
      (hrow x hx) (hq x).2

#print axioms choose

end
end Chow.Q
