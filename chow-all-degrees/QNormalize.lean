import QFinalTarget
import Mathlib.Data.Finset.Max

/-!
Normalize the quadratic score without changing any labels. A positive
translation removes ties. Scale by the smallest attained absolute value
whose closed slab contains enough probability.
-/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace NormalizeProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma shift (f : Cube ι → ℝ) :
    ∃ δ : ℝ, (∀ x, f x + δ ≠ 0) ∧ ∀ x, sgn (f x) = sgn (f x + δ) := by
  let halfGap (x : Cube ι) := if f x < 0 then -f x / 2 else 1
  obtain ⟨y, _, hmin⟩ := exists_min_image univ halfGap univ_nonempty
  have hp : 0 < halfGap y := by unfold halfGap; split <;> linarith
  have hn (x : Cube ι) (h : f x < 0) : f x + halfGap y < 0 := by
    have hu := hmin x (mem_univ _)
    rw [show halfGap x = -f x / 2 from if_pos h] at hu
    linarith
  refine ⟨halfGap y, ?_, ?_⟩
  · intro x
    rcases lt_or_ge (f x) 0 with h | h
    · exact (hn x h).ne
    · exact (add_pos_of_nonneg_of_pos h hp).ne'
  · intro x
    unfold sgn
    by_cases h : f x < 0
    · rw [if_pos h, if_pos (hn x h)]
    · rw [if_neg h, if_neg (by linarith)]

private lemma radius (p : Cube ι → ℝ) (hp : ∀ x, 0 < p x) (L : ℕ) :
    ∃ r : ℝ, 0 < r ∧ err L ≤ prob (fun x => p x ≤ r) ∧ prob (fun x => p x < r) ≤ err L := by
  let A := univ.filter fun y => err L ≤ prob (fun x => p x ≤ p y)
  have he : err L ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hA : A.Nonempty := by
    obtain ⟨y, _, hmax⟩ := exists_max_image univ p univ_nonempty
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hc : (Fintype.card (Cube ι):ℝ) ≠ 0 := by positivity
    have h (x : Cube ι) : p x ≤ p y := hmax x (mem_univ _)
    simpa [prob, avg, h, hc] using he
  obtain ⟨y, hy, hmin⟩ := exists_min_image A p hA
  refine ⟨p y, hp y, (mem_filter.mp hy).2, ?_⟩
  let U := univ.filter fun x => p x < p y
  by_cases hu : U.Nonempty
  · obtain ⟨z, hz, hmax⟩ := exists_max_image U p hu
    have hzy := (mem_filter.mp hz).2
    have eq : (fun x => p x < p y) = (fun x => p x ≤ p z) := by
      funext x
      exact propext ⟨fun h => hmax x (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun h => h.trans_lt hzy⟩
    rw [eq]
    exact le_of_not_ge (fun h => hzy.not_ge (hmin z (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · have h (x : Cube ι) : ¬p x < p y := fun hx =>
      hu ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    simp [prob, avg, h, err]

omit [DecidableEq ι] in
private lemma scaled (c δ r : ℝ) (a : ι → ℝ) (M : ι → ι → ℝ) (x : Cube ι) :
    score ((c+δ)/r) (fun i => a i/r) (fun i j => M i j/r) x = (score c a M x + δ)/r := by
  have hl : lin (fun i => a i / r) x = lin a x / r := by
    simp only [lin, div_mul_eq_mul_div, sum_div]
  have hq : quad (fun i j => M i j / r) x = quad M x / r := by
    simp only [quad, div_mul_eq_mul_div, ← sum_div]
    ring
  rw [score, hl, hq, score]
  ring

end NormalizeProof

open NormalizeProof in
theorem normalize : Normalize := by
  intro ι _ _ L c a M _ hv
  obtain ⟨δ, hn, hs⟩ := shift (score c a M)
  obtain ⟨r, hr, hclosed, hopen⟩ := NormalizeProof.radius (fun x => |score c a M x + δ|)
    (fun x => abs_pos.mpr (hn x)) L
  refine ⟨(c+δ)/r, fun i => a i/r, fun i j => M i j/r, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i => (congrArg (· / r) (hv.1 i)).trans (zero_div r),
      fun i j => congrArg (· / r) (hv.2 i j)⟩
  · intro x
    rw [scaled]
    exact div_ne_zero (hn x) hr.ne'
  · intro x
    rw [scaled, hs x]
    simp only [sgn, div_lt_iff₀ hr, zero_mul]
  · simpa only [scaled, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using hclosed
  · simpa only [scaled, abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] using hopen

#print axioms Chow.Q.normalize
end
end Chow.Q
