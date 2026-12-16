import ChowInterfaces
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Quantiles of a tie-free finite score. The chosen radius includes all
ties on the boundary of the closed slab and excludes them from its interior. -/
namespace Chow
noncomputable section
open Finset

private theorem quantile {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Cube ι → ℝ) (hp : ∀ x, 0 < p x) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ t ≤ prob (fun x => p x ≤ r) ∧ prob (fun x => p x < r) ≤ t := by
  classical
  let A := univ.filter (fun y => t ≤ prob (fun x => p x ≤ p y))
  have hA : A.Nonempty := by
    obtain ⟨y, _, hmax⟩ := exists_max_image univ p univ_nonempty
    have hu : (fun x => p x ≤ p y) = (fun _ => True) :=
      funext fun x => propext (iff_true_intro (hmax x (mem_univ _)))
    have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [hu]
    simpa [prob,avg,hc] using ht'
  obtain ⟨y,hy,hmin⟩ := exists_min_image A p hA
  refine ⟨p y,hp y,(mem_filter.mp hy).2,?_⟩
  let D := univ.filter (fun x => p x < p y)
  by_cases hd : D.Nonempty
  · obtain ⟨z,hz,hmax⟩ := exists_max_image D p hd
    have hzy := (mem_filter.mp hz).2
    have same : (fun x => p x < p y) = (fun x => p x ≤ p z) := by
      funext x
      exact propext ⟨fun h => hmax x (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun h => lt_of_le_of_lt h hzy⟩
    rw [same]
    exact le_of_not_ge (fun h => hzy.not_ge (hmin z (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · have empty : (fun x => p x < p y) = (fun _ => False) := by
      funext x
      exact propext (iff_false_intro (fun h => hd ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    rw [empty]
    simpa [prob,avg] using ht

/-- Normalize by the least attained radius carrying the desired mass. -/
theorem scale_exists (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (L : ℕ) (_hL : 1000 ≤ L) (ha : ∀ x, lin a x ≠ 0) :
    ∃ a' : ι → ℝ, err L ≤ prob (fun x => |lin a' x| ≤ 1) ∧
      prob (fun x => |lin a' x| < 1) ≤ err L ∧
      ∀ x, sgn (lin a' x) = sgn (lin a x) := by
  have he : err L ≤ 1 := by
    rw [err, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨r, hr, hclosed, hopen⟩ := quantile (fun x => |lin a x|)
    (fun x => abs_pos.mpr (ha x)) (err L) (by unfold err; positivity) he
  let a' : ι → ℝ := fun i => a i / r
  have score (x : Cube ι) : lin a' x = lin a x / r := by
    simp only [lin,a',div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,sum_mul]
  refine ⟨a',?_,?_,?_⟩
  · simpa only [score, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using hclosed
  · simpa only [score, abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] using hopen
  · intro x
    simp only [sgn,score,div_lt_iff₀ hr,zero_mul]

theorem homogeneous_chow : SlabChow → HomogeneousChow := by
  intro slab ι _ _ a g L hL hg ha
  obtain ⟨a',hclosed,hopen,hs⟩ := scale_exists ι a L hL ha
  simpa only [hs] using slab ι a' g L hL hg hclosed hopen

#print axioms scale_exists
#print axioms homogeneous_chow

end
end Chow
