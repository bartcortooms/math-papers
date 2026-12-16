import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
Uniform sampling of an affine map on the binary cube.
The one-point and two-point laws are stated with denominators cleared.
-/

namespace SharpSpan
open Finset
noncomputable section

theorem uniform_image_sum {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (g : A → B)
    (add : ∀ a b, g (a + b) = g a + g b) (onto : Function.Surjective g)
    (f : B → ℝ) :
    (∑ a, f (g a)) * (Fintype.card B : ℝ) =
      (Fintype.card A : ℝ) * ∑ b, f b := by
  have shift (b : B) : ∑ a, f (g a + b) = ∑ a, f (g a) := by
    obtain ⟨c, rfl⟩ := onto b
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun a =>
      congrArg f (add a c).symm
  calc
    _ = ∑ _b : B, ∑ a, f (g a) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ b, ∑ a, f (g a + b) := by simp_rw [shift]
    _ = ∑ a, ∑ b, f (g a + b) := sum_comm
    _ = ∑ _a : A, ∑ b, f b := by
      apply sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (Equiv.addLeft (g a)) _ _ fun _ => rfl
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable {h : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The constant term and the images of the coordinate vectors specify the map. -/
def affineEval (d : V × (Fin h → V)) (x : Fin h → ZMod 2) : V :=
  d.1 + ∑ i, x i • d.2 i

theorem affineEval_add (d e : V × (Fin h → V)) (x : Fin h → ZMod 2) :
    affineEval (d + e) x = affineEval d x + affineEval e x := by
  simp only [affineEval, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]
  abel

/-- Two distinct arguments admit any prescribed pair of values. -/
theorem affineEval_pair_surjective {x y : Fin h → ZMod 2} (hxy : x ≠ y) :
    Function.Surjective (fun d : V × (Fin h → V) => (affineEval d x, affineEval d y)) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h'
    exact hxy (funext fun i => by_contra fun hne => h' ⟨i, hne⟩)
  have binary : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have diff : y i - x i = 1 := binary _ (sub_ne_zero.mpr hi.symm)
  rintro ⟨a, b⟩
  let v : Fin h → V := fun j => if i = j then b - a else 0
  have slope (z : Fin h → ZMod 2) : (∑ j, z j • v j) = z i • (b - a) := by
    rw [sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v, Ne.symm hj]
    · simp
  refine ⟨(a - x i • (b - a), v), Prod.ext ?_ ?_⟩
  · change a - x i • (b - a) + (∑ j, x j • v j) = a
    rw [slope, sub_add_cancel]
  · change a - x i • (b - a) + (∑ j, y j • v j) = b
    rw [slope]
    calc
      _ = a + (y i - x i) • (b - a) := by rw [sub_smul]; abel
      _ = b := by rw [diff, one_smul]; abel

variable [Fintype V]

theorem affineEval_sum (x : Fin h → ZMod 2) (f : V → ℝ) :
    (∑ d : V × (Fin h → V), f (affineEval d x)) * (Fintype.card V : ℝ) =
      (Fintype.card (V × (Fin h → V)) : ℝ) * ∑ a, f a := by
  refine uniform_image_sum (fun d : V × (Fin h → V) => affineEval d x)
      (fun a b => affineEval_add a b x) ?_ f
  intro a
  exact ⟨(a, 0), by simp [affineEval]⟩

theorem affineEval_pair_sum {x y : Fin h → ZMod 2} (hxy : x ≠ y) (f : V → V → ℝ) :
    (∑ d : V × (Fin h → V), f (affineEval d x) (affineEval d y)) *
      (Fintype.card V : ℝ)^2 =
      (Fintype.card (V × (Fin h → V)) : ℝ) * ∑ a, ∑ b, f a b := by
  have hpair := uniform_image_sum
    (fun d : V × (Fin h → V) => (affineEval d x, affineEval d y))
    (fun a b => Prod.ext (affineEval_add a b x) (affineEval_add a b y))
    (affineEval_pair_surjective hxy) (fun p => f p.1 p.2)
  rw [Fintype.card_prod V V, Nat.cast_mul, ← pow_two, Fintype.sum_prod_type' f] at hpair
  exact hpair

end
end SharpSpan
