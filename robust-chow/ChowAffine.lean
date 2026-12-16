import ChowInterfaces
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove ties in a finite threshold function and homogenize it with a fresh bit. -/

namespace Chow
noncomputable section
open Finset

namespace Affine
variable {ι : Type}

/-- Multiply all old signs by the fresh sign at index `none`. -/
def project (y : Cube (Option ι)) : Cube ι :=
  fun i => if y none then y (some i) else !(y (some i))

def pair (z : Bool) (x : Cube ι) : Cube (Option ι)
  | none => z
  | some i => if z then x i else !(x i)

def split : Cube (Option ι) ≃ Bool × Cube ι where
  toFun y := (y none, project y)
  invFun p := pair p.1 p.2
  left_inv := by
    intro y
    funext j
    cases j with
    | none => rfl
    | some i => cases h : y none <;> simp [pair, project, h]
  right_inv := by
    rintro ⟨z, x⟩
    refine Prod.ext rfl ?_
    funext i
    cases z <;> simp [pair, project]

def weights (a : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => -s
  | some i => a i

def homogenize (f : Cube ι → ℝ) (y : Cube (Option ι)) : ℝ :=
  bit (y none) * f (project y)

lemma bit_project (y : Cube (Option ι)) (i : ι) :
    bit (project y i) = bit (y none) * bit (y (some i)) := by
  cases h : y none <;> cases k : y (some i) <;> simp [project, bit, zi, h, k]

private lemma sign_mul {r : ℝ} (hr : r ≠ 0) (z : Bool) :
    sgn (bit z * r) = bit z * sgn r := by
  cases z with
  | false =>
    rcases lt_or_gt_of_ne hr with h | h
    · simp [bit, zi, sgn, h, not_lt.mpr h.le]
    · simp [bit, zi, sgn, h, not_lt.mpr h.le]
  | true => simp [bit, zi]

theorem abs_homogenize (f : Cube ι → ℝ) (y : Cube (Option ι)) :
    |homogenize f y| = |f (project y)| := by
  rw [homogenize, abs_mul]
  cases h : y none <;> simp [bit, zi]

variable [Fintype ι]

theorem lin_weights (a : ι → ℝ) (s : ℝ) (y : Cube (Option ι)) :
    lin (weights a s) y = bit (y none) * (lin a (project y) - s) := by
  have hs : (∑ i, a i * bit (y (some i))) = bit (y none) * lin a (project y) := by
    rw [lin, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [bit_project]
    cases h : y none <;> simp [bit, zi]
  rw [lin, Fintype.sum_option]
  simp only [weights]
  rw [hs]
  ring

theorem lin_weights_ne (a : ι → ℝ) (s : ℝ) (hne : ∀ x, lin a x - s ≠ 0)
    (y : Cube (Option ι)) : lin (weights a s) y ≠ 0 := by
  rw [lin_weights]
  exact mul_ne_zero (by cases h : y none <;> simp [bit, zi]) (hne _)

theorem sign_weights (a : ι → ℝ) (s : ℝ) (hne : ∀ x, lin a x - s ≠ 0)
    (y : Cube (Option ι)) :
    sgn (lin (weights a s) y) = homogenize (fun x => sgn (lin a x - s)) y := by
  rw [lin_weights]
  exact sign_mul (hne _) _

variable [DecidableEq ι]

/-- As equality belongs to the positive class, shift down into the nearest gap. -/
theorem strict_threshold (a : ι → ℝ) (t : ℝ) :
    ∃ s < t, (∀ x, lin a x - s ≠ 0) ∧ ∀ x, sgn (lin a x - s) = sgn (lin a x - t) := by
  let lower := univ.filter fun x => lin a x < t
  have gap : ∃ s < t, ∀ x, lin a x < t → lin a x < s := by
    by_cases h : lower.Nonempty
    · obtain ⟨y, hy, hmax⟩ := exists_max_image lower (lin a) h
      have hyt : lin a y < t := (mem_filter.mp hy).2
      refine ⟨(lin a y + t) / 2, by linarith, fun x hx => ?_⟩
      exact lt_of_le_of_lt (hmax x (mem_filter.mpr ⟨mem_univ _, hx⟩)) (by linarith)
    · exact ⟨t - 1, by linarith, fun x hx =>
        False.elim (h ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)⟩
  obtain ⟨s, hs, hgap⟩ := gap
  refine ⟨s, hs, fun x => ?_, fun x => ?_⟩
  · rcases lt_or_ge (lin a x) t with hx | hx
    · exact ne_of_lt (sub_neg.mpr (hgap x hx))
    · exact ne_of_gt (sub_pos.mpr (hs.trans_le hx))
  · unfold sgn
    rcases lt_or_ge (lin a x) t with hx | hx
    · rw [if_pos (sub_neg.mpr (hgap x hx)), if_pos (sub_neg.mpr hx)]
    · rw [if_neg (not_lt.mpr (sub_nonneg.mpr (hs.le.trans hx))),
        if_neg (not_lt.mpr (sub_nonneg.mpr hx))]

/-- Projecting the enlarged uniform cube gives the old uniform cube. -/
theorem avg_project (f : Cube ι → ℝ) : avg (fun y => f (project y)) = avg f := by
  have hs : (∑ y : Cube (Option ι), f (project y)) = ∑ p : Bool × Cube ι, f p.2 :=
    Fintype.sum_equiv split _ _ fun _ => rfl
  unfold avg
  rw [hs, Fintype.sum_prod_type, Fintype.card_congr (split (ι := ι)), Fintype.card_prod]
  change (∑ _z : Bool, ∑ x, f x) / _ = _
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, Fintype.card_bool]
  exact mul_div_mul_left _ _ (by norm_num)

theorem avg_abs_homogenize (f : Cube ι → ℝ) :
    avg (fun y => |homogenize f y|) = avg (fun x => |f x|) := by
  simp only [abs_homogenize]
  exact avg_project (fun x => |f x|)

theorem corr_none (f : Cube ι → ℝ) : corr (homogenize f) none = avg f := by
  rw [corr, ← avg_project f]
  congr 1
  funext y
  unfold homogenize
  cases h : y none <;> simp [bit, zi]

theorem corr_some (f : Cube ι → ℝ) (i : ι) : corr (homogenize f) (some i) = corr f i := by
  rw [corr, corr, ← avg_project (fun x => f x * bit (x i))]
  congr 1
  funext y
  rw [homogenize, bit_project]
  ring

theorem energy_corr_homogenize (f : Cube ι → ℝ) :
    energy (corr (homogenize f)) = (avg f)^2 + energy (corr f) := by
  unfold energy
  rw [Fintype.sum_option]
  simp only [corr_none, corr_some]

end Affine

open Affine

theorem affine_chow : HomogeneousChow → RobustChow := by
  intro hom ι inst dec a t g L hL hg D herr
  obtain ⟨s, _, hne, hsign⟩ := strict_threshold a t
  have hg' (y) : |homogenize g y| ≤ 1 := (abs_homogenize g y).trans_le (hg _)
  have heq : (fun y => sgn (lin (weights a s) y) - homogenize g y) = homogenize D := by
    funext y
    rw [sign_weights a s hne]
    simp only [homogenize, D, hsign, mul_sub]
  have h := hom (Option ι) (weights a s) (homogenize g) L hL hg' (lin_weights_ne a s hne)
  rw [heq] at h
  dsimp only at h
  rw [avg_abs_homogenize, energy_corr_homogenize] at h
  exact h herr

#print axioms affine_chow

end
end Chow
