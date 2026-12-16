import USeedTarget
import Mathlib.Data.Fintype.Option

/-! A tilted majority on three signs. The two values of the scale distinguish
unanimity from a two-to-one vote. Each class contributes half the density
mass and half the correlation with each individual sign. -/
namespace Hierarchy
noncomputable section
open Finset

namespace MajorityProof
private abbrev I := Option Bool

private def point (a b c : Bool) : Cube I
  | none => a
  | some false => b
  | some true => c

private theorem avg_eight (F : Cube I → ℝ) :
    avg F =
      ((F (point true true true) + F (point true true false) +
       (F (point true false true) + F (point true false false))) +
       (F (point false true true) + F (point false true false) +
       (F (point false false true) + F (point false false false)))) / 8 := by
  let e : (Bool × Bool × Bool) ≃ Cube I :=
    { toFun := fun z => point z.1 z.2.1 z.2.2
      invFun := fun x => (x none, x (some false), x (some true))
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext (_ | (_ | _)) <;> rfl }
  unfold avg
  rw [← e.sum_comp F, ← Fintype.card_congr e]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, e]

private def score (x : Cube I) : ℝ :=
  bit (x none) + bit (x (some false)) + bit (x (some true))

private def majority (x : Cube I) : ℝ :=
  if x none = x (some false) then bit (x none) else bit (x (some true))

private def unanimous (x : Cube I) : Bool :=
  x none == x (some false) && x none == x (some true)

private def scale (x : Cube I) : ℝ := if unanimous x then 3/2 else 4/5
private def density (x : Cube I) : ℝ := if unanimous x then 2 else 2/3

private theorem homogeneous : Homogeneous 1 score := by
  have term (i : I) := Homogeneous.term {i} (d := 1) (by simp)
  simpa only [score, chi, prod_singleton] using
    ((term none).add (term (some false))).add (term (some true))

private theorem strict (x : Cube I) : 0 < score x * majority x := by
  unfold score majority
  cases x none <;> cases x (some false) <;> cases x (some true) <;> norm_num [bit]

private theorem mean_zero (φ : ℝ → ℝ) :
    moment (fun x => majority x * φ (scale x)) ∅ = 0 := by
  rw [Switch.moment_nil, avg_eight]
  simp [majority, bit, scale, unanimous, point]
  ring

private theorem corr (φ : ℝ → ℝ) (i : I) :
    moment (fun x => majority x * φ (scale x)) {i} =
      (φ (3/2) + φ (4/5)) / 4 := by
  rw [moment, avg_eight]
  rcases i with _ | (_ | _) <;>
    simp [majority, scale, unanimous, chi, point, bit] <;> ring

private theorem weighted (φ : ℝ → ℝ) :
    avg (fun x => density x * φ (scale x)) = (φ (3/2) + φ (4/5)) / 2 := by
  rw [avg_eight]
  simp [density, scale, unanimous, point]
  ring

private theorem base : Tilt 1 score majority scale density := by
  have hnil : moment majority ∅ = 0 := by simpa using mean_zero (fun _ => 1)
  refine ⟨homogeneous, strict, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]
    unfold majority
    split <;> exact h _
  · intro x
    unfold scale
    split <;> norm_num
  · intro x
    unfold density
    split <;> norm_num
  · intro S hs
    rw [card_eq_zero.mp (show S.card = 0 by omega), hnil]
  · intro φ S hs
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, mean_zero, hnil, zero_mul]
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    have hi : moment majority {i} = (1 + 1) / 4 := by simpa only [mul_one] using corr (fun _ => 1) i
    rw [corr, hi, weighted]
    ring
  · rw [avg_eight]
    norm_num [scale, unanimous, point]
  · rw [avg_eight]
    norm_num [density, scale, unanimous, point]

end MajorityProof
open MajorityProof

theorem tilt_base : TiltBase :=
  ⟨I, inferInstance, inferInstance, score, majority, scale, density, base⟩

#print axioms Hierarchy.tilt_base

end
end Hierarchy
