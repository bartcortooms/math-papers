import DLBase
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The cutoff of Section 2. Truncated subtraction on natural numbers
extends the initial step to the left by its value at zero. -/

namespace DL
open Finset
noncomputable section

namespace Cut

/-- Average over the shifts by 0 through L-1, inclusive. -/
def avg (L : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ range L, f (j-i)) / L

theorem diff_avg (L : ℕ) (f : ℕ → ℝ) (h j : ℕ) :
    diff (avg L f) h j = avg L (diff f h) j := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [diff, ih, ih]
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    apply congrArg (fun x : ℝ => x / L)
    apply sum_congr rfl
    intro i _
    rw [diff, show j - 1 - i = j - i - 1 by omega]

/-- At the next order all interior terms of the moving average cancel. -/
theorem diff_step (L : ℕ) (f : ℕ → ℝ) (h j : ℕ) :
    diff (avg L f) (h+1) j = (diff f h (j-L) - diff f h j) / L := by
  rw [diff_avg]
  unfold avg
  apply congrArg (fun x : ℝ => x / L)
  calc
    _ = ∑ i ∈ range L, (diff f h (j-(i+1)) - diff f h (j-i)) := by
      apply sum_congr rfl
      intro i _
      rw [diff, Nat.sub_sub]
    _ = _ := by simpa using sum_range_sub (fun i => diff f h (j-i)) L

theorem avg_bound (L : ℕ) (hL : 0 < L) (f : ℕ → ℝ) (b : ℝ)
    (hf : ∀ j, |f j| ≤ b) (j : ℕ) : |avg L f j| ≤ b := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ range L, |f (j-i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range L, b := sum_le_sum fun i _ => hf (j-i)
    _ = b * L := by simp [mul_comm]

def len (d : ℕ) (H : ℝ) (n : ℕ) : ℕ :=
  ⌈(d : ℝ) / (H * ((n:ℝ)+1))⌉₊

variable {d : ℕ} {H : ℝ}

theorem len_pos (hd : (0:ℝ) < d) (hH : 0 < H) (n : ℕ) : 0 < len d H n := by
  unfold len
  rw [Nat.lt_ceil, Nat.cast_zero]
  positivity

theorem len_bound (hd : (0:ℝ) < d) (hH : 0 < H) (n : ℕ) :
    2 / (len d H n : ℝ) ≤ 2 * H / d * ((n:ℝ)+1) := by
  have hp : (0:ℝ) < len d H n := by exact_mod_cast len_pos hd hH n
  have h : (d:ℝ) / (H * ((n:ℝ)+1)) ≤ len d H n := Nat.le_ceil _
  have hn := (div_le_iff₀ (by positivity : 0 < H * ((n:ℝ)+1))).mp h
  rw [div_le_iff₀ hp]
  calc
    (2:ℝ) = 2 / d * d := (div_mul_cancel₀ _ (ne_of_gt hd)).symm
    _ ≤ 2 / d * (len d H n * (H * ((n:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- The total largest possible shift after n moving averages. -/
theorem budget (hd : (0:ℝ) < d) (n : ℕ) (hn : 0 < harm n) :
    (∑ i ∈ range n, (len d (harm n) i - 1)) ≤ d := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range n, (d:ℝ) / (harm n * ((i:ℝ)+1)) := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_sub (len_pos hd hn i), Nat.cast_one, sub_le_iff_le_add]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (d:ℝ) / (harm n * ((i:ℝ)+1)))).le
    _ = (d:ℝ)/harm n * harm n := by
      conv_rhs => rhs; unfold harm
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := div_mul_cancel₀ _ hn.ne'

def smooth (d : ℕ) (H : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j ≤ d then 1 else 0
  | n+1 => avg (len d H n) (smooth d H n)

theorem plateau (hd : (0:ℝ) < d) (hH : 0 < H) (n j : ℕ) (hj : j ≤ d) :
    smooth d H n j = 1 := by
  induction n generalizing j with
  | zero => simp [smooth, hj]
  | succ n ih =>
    have hp : (0:ℝ) < len d H n := by exact_mod_cast len_pos hd hH n
    rw [smooth, avg, div_eq_iff hp.ne', one_mul]
    calc
      _ = ∑ _i ∈ range (len d H n), (1:ℝ) :=
        sum_congr rfl fun i _ => ih _ ((Nat.sub_le _ _).trans hj)
      _ = _ := by simp

theorem vanishes (n j : ℕ) (hj : d + (∑ i ∈ range n, (len d H i - 1)) < j) :
    smooth d H n j = 0 := by
  induction n generalizing j with
  | zero =>
    simp at hj
    simp [smooth, not_le.mpr hj]
  | succ n ih =>
    rw [sum_range_succ] at hj
    rw [smooth, avg, sum_eq_zero, zero_div]
    intro i hi
    have := mem_range.mp hi
    exact ih _ (by omega)

theorem smooth_bound (hd : (0:ℝ) < d) (hH : 0 < H) (n h : ℕ) (hh : h ≤ n) (j : ℕ) :
    |diff (smooth d H n) h j| ≤ (2*H/d)^h * (h.factorial : ℝ) := by
  induction n generalizing h j with
  | zero =>
    have : h = 0 := by omega
    subst h
    simp only [diff, smooth]
    split <;> simp
  | succ n ih =>
    rw [smooth]
    by_cases hsmall : h ≤ n
    · rw [diff_avg]
      exact avg_bound _ (len_pos hd hH n) _ _ (ih h hsmall) j
    have : h = n+1 := by omega
    subst h
    let B := (2*H/d)^n * (n.factorial : ℝ)
    let L := len d H n
    have hp : (0:ℝ) < L := by exact_mod_cast len_pos hd hH n
    rw [diff_step, abs_div, abs_of_pos hp]
    calc
      _ ≤ (B + B) / L := by
        apply div_le_div_of_nonneg_right _ hp.le
        exact (abs_sub _ _).trans (add_le_add (ih _ le_rfl _) (ih _ le_rfl _))
      _ = 2 / (L:ℝ) * B := by ring
      _ ≤ (2*H/d * ((n:ℝ)+1)) * B :=
        mul_le_mul_of_nonneg_right (len_bound hd hH n) (by unfold B; positivity)
      _ = _ := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        unfold B
        ring

end Cut

/-- A compact cutoff with controlled differences to order twice the width. -/
theorem cutoff_exists (w d : ℕ) (hw : 1 ≤ w) (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) :
    ∃ φ : ℕ → ℝ, (∀ j, j ≤ d → φ j = 1) ∧ (∀ j, 2*d < j → φ j = 0) ∧
      ∀ h, h ≤ 2*w → ∀ j, |diff φ h j| ≤ (2*harm (2*w)/d)^h * (h.factorial : ℝ) := by
  have hH : 0 < harm (2*w) := by
    unfold harm
    exact sum_pos (fun _ _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩
  have hp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  refine ⟨Cut.smooth d (harm (2*w)) (2*w), Cut.plateau hp hH _, ?_,
    Cut.smooth_bound hp hH _⟩
  intro j hj
  apply Cut.vanishes
  have := Cut.budget hp _ hH
  omega

end
end DL
