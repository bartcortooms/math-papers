import HierarchyCube

/-!
The old block contributes with probability one half. Its degree d+1
moments are exactly cancelled by the absolute mass of the fresh block.
A nonzero moment from the selector t costs at least one degree.
-/
namespace Hierarchy.Switch
noncomputable section
open Finset

variable {ι κ : Type}

def discrepancy (D R : Cube ι → ℝ) (U : Cube κ → ℝ) (a : ℝ) :
    Cube (Inputs ι κ) → ℝ :=
  fun x =>
    join (join D (fun _ => 1)) off x + join (join (fun _ => 1) U) t x / 2 -
      join (join R (fun y => |U y|)) on x / a

def errorPart (ι : Type) (V : Cube κ → ℝ) : Cube (Inputs ι κ) → ℝ :=
  fun x => join (join (fun _ => 1) V) t x / 2

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {d : ℕ} {D R : Cube ι → ℝ} {U V : Cube κ → ℝ} {a : ℝ}

private lemma cancel (old : Residual (d+1) D R)
    (ha : a = avg (fun y => |U y|)) (hpos : 0 < a)
    (A : Finset ι) (B : Finset κ) (T : Finset Bool)
    (h : A.card + B.card + T.card ≤ d+1) :
    moment D A * moment (fun _ => 1) B * moment off T =
      moment R A * moment (fun y => |U y|) B * moment on T / a := by
  rw [old.2 A (by omega)]
  by_cases he : A.card < d + 1
  · rw [← old.2 A he.le, old.1 A he]
    ring
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  have ht : T = ∅ := card_eq_zero.mp (by omega)
  rw [hb, ht, moment_nil, moment_nil, moment_nil, moment_nil, avg_const,
      avg_on, avg_off, ← ha]
  field_simp

lemma moment_identity (old : Residual (d+1) D R)
    (ha : a = avg (fun y => |U y|)) (hpos : 0 < a)
    (A : Finset ι) (B : Finset κ) (T : Finset Bool)
    (h : A.card + B.card + T.card ≤ d+1) :
    moment (discrepancy D R U a) ((A.disjSum B).disjSum T) =
      moment (fun _ => 1) A * moment U B * moment t T / 2 := by
  unfold discrepancy
  simp only [moment_sub, moment_add, moment_div, moment_join]
  rw [cancel old ha hpos A B T h]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma split_test (I : Finset (Inputs ι κ)) :
    ∃ (A : Finset ι) (B : Finset κ) (T : Finset Bool),
      I = (A.disjSum B).disjSum T := by
  refine ⟨I.toLeft.toLeft, I.toLeft.toRight, I.toRight, ?_⟩
  rw [toLeft_disjSum_toRight, toLeft_disjSum_toRight]

lemma new_residual (old : Residual (d+1) D R) (fresh : Residual d U V)
    (ha : a = avg (fun y => |U y|)) (hpos : 0 < a) :
    Residual (d+1) (discrepancy D R U a) (errorPart ι V) := by
  constructor
  · intro S hs
    obtain ⟨A, B, T, rfl⟩ := split_test S
    rw [card_disjSum, card_disjSum] at hs
    rw [moment_identity old ha hpos A B T hs.le]
    by_cases h : T.card = 0
    · rw [card_eq_zero.mp h, moment_nil, avg_t, mul_zero, zero_div]
    · rw [fresh.1 B (by omega), mul_zero, zero_mul, zero_div]
  · intro S hs
    obtain ⟨A, B, T, rfl⟩ := split_test S
    rw [card_disjSum, card_disjSum] at hs
    rw [moment_identity old ha hpos A B T hs]
    unfold errorPart
    rw [moment_div, moment_join, moment_join]
    by_cases h : T.card = 0
    · rw [card_eq_zero.mp h, moment_nil, avg_t, mul_zero, mul_zero]
    · rw [fresh.2 B (by omega)]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma error_bound {N : ℕ} (h : ∀ y, |V y| ≤ eps N / 2) (x : Cube (Inputs ι κ)) :
    |errorPart ι V x| ≤ eps N / 2 := by
  have hp : 0 < eps N := by unfold eps; positivity
  have hy := h ((x ∘ Sum.inl) ∘ Sum.inr)
  simp only [errorPart, join, one_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases t_cases (x ∘ Sum.inr) with ht | ht | ht <;> rw [ht] <;> norm_num <;> linarith

end
end Hierarchy.Switch
