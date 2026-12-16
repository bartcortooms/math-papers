import TransferDefs
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer cutoff for the two shifts in the circuit commutator.
The averaging lengths and budget follow decision-lists/DLCutoff.lean.
Here the initial step extends to all negative integers and every mixed
difference is estimated by ordinary forward differences on the line. -/
namespace CircuitTransfer
noncomputable section
open Finset PathShift

namespace Cut

def avg (L : ℕ) (f : ℤ → ℝ) (j : ℤ) : ℝ :=
  (∑ i ∈ range L, f (j-i)) / L

theorem diff_avg (L : ℕ) (f : ℤ → ℝ) (h : ℕ) (j : ℤ) :
    diff 1 (avg L f) h j = avg L (diff 1 f h) j := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [diff, ih, ih]
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    apply congrArg (fun x : ℝ => x / L)
    apply sum_congr rfl
    intro i _
    rw [diff, show j + 1 - i = j - i + 1 by omega]

/-- The extra forward difference leaves just the two endpoints. -/
theorem diff_step (L : ℕ) (f : ℤ → ℝ) (h : ℕ) (j : ℤ) :
    diff 1 (avg L f) (h+1) j = (diff 1 f h (j+1) - diff 1 f h (j+1-L)) / L := by
  rw [diff_avg]
  unfold avg
  apply congrArg (fun x : ℝ => x / L)
  calc
    _ = ∑ i ∈ range L, (diff 1 f h (j+1-i) - diff 1 f h (j+1-↑(i+1 : ℕ))) := by
      apply sum_congr rfl
      intro i _
      rw [diff, show j+1-i = j-i+1 by omega, show j+1-↑(i+1 : ℕ) = j-i by omega]
    _ = _ := by simpa using sum_range_sub' (fun i : ℕ => diff 1 f h (j+1-i)) L

theorem avg_bound (L : ℕ) (hL : 0 < L) (f : ℤ → ℝ) (b : ℝ)
    (hf : ∀ j, |f j| ≤ b) (j : ℤ) : |avg L f j| ≤ b := by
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

def smooth (d : ℕ) (H : ℝ) : ℕ → ℤ → ℝ
  | 0 => fun j => if j ≤ d then 1 else 0
  | n+1 => avg (len d H n) (smooth d H n)

theorem plateau (hd : (0:ℝ) < d) (hH : 0 < H) (n : ℕ) (j : ℤ) (hj : j ≤ d) :
    smooth d H n j = 1 := by
  induction n generalizing j with
  | zero => simp [smooth, hj]
  | succ n ih =>
    have hp : (0:ℝ) < len d H n := by exact_mod_cast len_pos hd hH n
    rw [smooth, avg, div_eq_iff hp.ne', one_mul]
    calc
      _ = ∑ _i ∈ range (len d H n), (1:ℝ) :=
        sum_congr rfl fun i _ => ih _ (by omega)
      _ = _ := by simp

theorem vanishes (n : ℕ) (j : ℤ)
    (hj : (d:ℤ) + (↑(∑ i ∈ range n, (len d H i - 1)) : ℤ) < j) :
    smooth d H n j = 0 := by
  induction n generalizing j with
  | zero =>
    simp at hj
    simp [smooth, not_le.mpr hj]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_add] at hj
    rw [smooth, avg, sum_eq_zero, zero_div]
    intro i hi
    have := mem_range.mp hi
    exact ih _ (by omega)

theorem smooth_bound (hd : (0:ℝ) < d) (hH : 0 < H) (n h : ℕ) (hh : h ≤ n) (j : ℤ) :
    |diff 1 (smooth d H n) h j| ≤ (2*H/d)^h * (h.factorial : ℝ) := by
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

private theorem step_a (f : ℤ → ℝ) (a b : ℕ) (j : ℤ) :
    mixed f (a+1) b j = mixed f a b (j-2) - mixed f a b j := by
  rw [sub_eq_add_neg j]
  rfl

private theorem step_b (f : ℤ → ℝ) (a b : ℕ) (j : ℤ) :
    mixed f a (b+1) j = mixed f a b (j+1) - mixed f a b j := by
  induction a generalizing j with
  | zero => rfl
  | succ a ih =>
    rw [step_a, step_a, step_a, ih, ih, show j-2+1 = j+1-2 by omega]
    ring

/-- Each shift by -2 costs a sum of two translates of one forward difference. -/
theorem mixed_bound (f : ℤ → ℝ) (B : ℝ) (a b : ℕ)
    (h : ∀ j : ℤ, |diff 1 f (a+b) j| ≤ B) (j : ℤ) :
    |mixed f a b j| ≤ 2^a * B := by
  induction a generalizing b j with
  | zero => simpa [mixed, diff] using h j
  | succ a ih =>
    have h' : ∀ i : ℤ, |diff 1 f (a+(b+1)) i| ≤ B := by
      rw [show a+(b+1) = a+1+b by omega]
      exact h
    have split : mixed f (a+1) b j =
        -(mixed f a (b+1) (j-2) + mixed f a (b+1) (j-1)) := by
      rw [step_a, step_b, step_b, show j-2+1 = j-1 by omega, sub_add_cancel]
      ring
    rw [split, abs_neg, pow_succ]
    exact ((abs_add_le ..).trans (add_le_add (ih _ h' _) (ih _ h' _))).trans_eq (by ring)

end Cut

theorem smooth_exists (W k : ℕ) (hw : 1 ≤ W) (hk : W ≤ k) :
    ∃ φ, Smooth W k φ := by
  have hH : 0 < harm (2*W) := by
    unfold harm
    exact sum_pos (fun _ _ => by positivity) ⟨0, mem_range.mpr (by omega)⟩
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨Cut.smooth k (harm (2*W)) (2*W), ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact Cut.plateau hp hH _ _ (by exact_mod_cast hj)
  · intro j hj
    apply Cut.vanishes
    have := Cut.budget hp _ hH
    omega
  · intro j
    simpa only [diff, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] using
      Cut.smooth_bound hp hH (2*W) 0 (Nat.zero_le _) j
  · intro a b hab j
    rw [diffBound, mul_assoc]
    exact Cut.mixed_bound _ _ a b (Cut.smooth_bound hp hH _ _ hab) j

#print axioms smooth_exists

end
end CircuitTransfer
