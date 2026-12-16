import Pruning

/-!
For a fixed nonzero binary input, evaluation of a matrix is a surjective
additive map of its columns. Thus a uniform matrix has the kernel law
used by the short-representation argument.
-/
namespace SharpSpan
open Finset
noncomputable section

theorem uniform_kernel {Ω W : Type} [AddCommGroup Ω] [AddCommGroup W]
    [Fintype Ω] [Fintype W] [DecidableEq W] (g : Ω → W)
    (add : ∀ a b, g (a + b) = g a + g b) (onto : Function.Surjective g) :
    uniformMean (fun ω => if g ω = 0 then (1:ℝ) else 0) = 1/(Fintype.card W:ℝ) := by
  have ho : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [uniformMean, div_eq_div_iff ho.ne' hw.ne']
  simpa using uniform_image_sum g add onto (fun w => if w = 0 then (1:ℝ) else 0)

theorem map_family {α W : Type} [Fintype α] [DecidableEq α] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] [DecidableEq W] :
    ∃ A : (α → W) → (α → ZMod 2) →ₗ[ZMod 2] W,
      ∀ x, x ≠ 0 → uniformMean (fun ω => if A ω x = 0 then (1:ℝ) else 0)
        = 1/(Fintype.card W:ℝ) := by
  let A (ω : α → W) : (α → ZMod 2) →ₗ[ZMod 2] W :=
    { toFun := fun x => ∑ i, x i • ω i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intro c x
        change (∑ i, (c • x) i • ω i) = c • ∑ i, x i • ω i
        simp only [Pi.smul_apply, smul_sum, smul_smul, smul_eq_mul] }
  refine ⟨A, ?_⟩
  intro x hx
  apply uniform_kernel (fun ω => A ω x)
  · intro a b
    change (∑ i, x i • (a i + b i)) = (∑ i, x i • a i) + ∑ i, x i • b i
    simp only [smul_add, sum_add_distrib]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      exact hx (funext fun i => by_contra fun hne => h ⟨i, hne⟩)
    have one : x i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
    intro w
    refine ⟨fun j => if i = j then w else 0, ?_⟩
    change (∑ j, x j • (if i = j then w else (0:W))) = w
    rw [sum_eq_single i]
    · simp [one]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

#print axioms map_family

end
end SharpSpan
