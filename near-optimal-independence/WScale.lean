import WDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the restriction probability and its two-stage realization. -/
namespace Witness
variable {L W r : ℕ} {α η τ : ℝ}

theorem scale (hl : 1 ≤ L) (hw : L ≤ W) (hr : 1 ≤ r) (hrw : r ≤ 2*W)
    (ha : 0 ≤ α) (he : 0 < η) (he1 : 2*η ≤ 1) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hat : α*τ ≤ Real.exp (-(10+1))) (het : η*τ ≤ Real.exp (-(10+1))) :
    let δ := η*τ*r/W
    0 < δ ∧ δ ≤ 1 ∧ (W:ℝ)*δ ≤ Real.exp (-(10+1))*r ∧
    (r ≤ L → ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p ≤ 2*η*L/W ∧ 0 ≤ q ∧ q ≤ 1 ∧ p*q = δ ∧
      (⌊α*L⌋₊:ℝ)*(2*q) ≤ Real.exp (-(10+1))*r) := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hl)
  have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hLW : (L:ℝ) ≤ W := by exact_mod_cast hw
  have hW := hL.trans_le hLW
  have hRW : (r:ℝ) ≤ 2*W := by exact_mod_cast hrw
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · apply (div_le_one hW).mpr
    calc
      _ ≤ η * (2*(W:ℝ)) :=
        mul_le_mul (mul_le_of_le_one_right he.le ht1) hRW hR.le he.le
      _ = 2*η*(W:ℝ) := by ring
      _ ≤ _ := mul_le_of_le_one_left hW.le he1
  · rw [mul_div_cancel₀ _ hW.ne']
    exact mul_le_mul_of_nonneg_right het hR.le
  · intro h
    let p := 2*η*L/W
    let q := τ*r/(2*L)
    have hq : 0 ≤ q := by unfold q; positivity
    refine ⟨p, q, by unfold p; positivity, ?_, le_rfl, hq, ?_, ?_, ?_⟩
    · apply (div_le_one hW).mpr
      exact (mul_le_of_le_one_left hL.le he1).trans hLW
    · apply (div_le_one (by positivity : 0 < 2*(L:ℝ))).mpr
      have hRL : (r:ℝ) ≤ L := by exact_mod_cast h
      exact ((mul_le_of_le_one_left hR.le ht1).trans hRL).trans
        (le_mul_of_one_le_left hL.le (by norm_num))
    · unfold p q
      field_simp
    · calc
        _ ≤ (α*L)*(2*q) := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
          (by positivity)
        _ = α*τ*r := by unfold q; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hat hR.le

#print axioms scale

end Witness
