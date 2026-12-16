import NegativeTest
import GatePruning
import HardSpan

/-!
Generate the negative examples of the formula argument with an
unconditioned uniform seed. Projecting each functional onto the affine
hyperplane of functionals taking u to one keeps every sample negative.
-/
namespace SharpSpan.Dyadic
open Finset Separation
noncomputable section

theorem negative_support {α W : Type} [Fintype α] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)] {t : ℕ}
    (cols : α → W) (u : W) (hu : u ≠ 0)
    (good : ∀ S : Finset α, S.Nonempty → S.card ≤ 2*t →
      (∑ i ∈ S, cols i) ≠ 0 ∧ (∑ i ∈ S, cols i) ≠ u) :
    ∃ Y : α → Module.Dual (ZMod 2) W → Bool,
      LocalProduct (uniformWeight _) Y (1/2) (2*t) ∧
      (∀ v, spanSignal cols u (marked Y v) = 0) ∧
      ∃ (a : α → Module.Dual (ZMod 2) W →ₗ[ZMod 2] ZMod 2) (c : α → ZMod 2),
        ∀ i v, Y i v = decide (a i v + c i = 1) := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hu
  let shift (f : Module.Dual (ZMod 2) W) := f + (1-f u) • g
  have normalized (f : Module.Dual (ZMod 2) W) : shift f u = 1 := by
    change f u + (1-f u) * g u = 1
    rw [hg]
    ring
  let Y := fun i f => zeroBit cols i (shift f)
  let proj := fun i => cols i - g (cols i) • u
  have valid (S : Finset α) (ne : S.Nonempty) (hs : S.card ≤ 2*t) :
      (∑ i ∈ S, proj i) ≠ 0 := by
    intro eq
    simp only [proj,sum_sub_distrib,← sum_smul,sub_eq_zero] at eq
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit (∑ i ∈ S, g (cols i)) with h | h
    · exact (good S ne hs).1 (by simpa only [h,zero_smul] using eq)
    · exact (good S ne hs).2 (by simpa only [h,one_smul] using eq)
  let toggle (i : α) (b : Bool) := if g (cols i) = 0 then b else !b
  have bit_eq (i : α) (f : Module.Dual (ZMod 2) W) :
      Y i f = toggle i (zeroBit proj i f) := by
    have value : shift f (cols i) = f (proj i) + g (cols i) := by
      change f (cols i) + (1-f u) * g (cols i) = f (cols i - g (cols i) • u) + g (cols i)
      rw [map_sub,map_smul,smul_eq_mul]
      ring
    have flip : ∀ a b : ZMod 2, decide (a+b = 0) =
        (if b = 0 then decide (a = 0) else !(decide (a = 0))) := by decide
    simp only [Y,zeroBit,toggle,value,flip]
  refine ⟨Y,?_,?_,?_⟩
  · intro S hs w
    simp only [bit_eq]
    apply (negative_local proj valid S hs (fun i b => w i (toggle i b))).trans
    apply prod_congr rfl
    intro i _
    by_cases h : g (cols i) = 0
    · simp [toggle,h]
    · simp [toggle,h]
      ring
  · intro f
    unfold spanSignal
    apply if_neg
    intro mem
    have zero := span_zero cols (shift f) (marked Y f) (fun _ hi => mem_marked.mp hi) mem
    exact one_ne_zero ((normalized f).symm.trans zero)

  · refine ⟨fun i => Module.Dual.eval (ZMod 2) W (proj i),fun i => g (cols i)+1,?_⟩
    intro i f
    have value : shift f (cols i) = f (proj i) + g (cols i) := by
      change f (cols i) + (1-f u) * g (cols i) = f (cols i - g (cols i) • u) + g (cols i)
      rw [map_sub,map_smul,smul_eq_mul]
      ring
    change decide (shift f (cols i) = 0) = decide (f (proj i) + (g (cols i)+1) = 1)
    rw [value, ← add_assoc]
    simp

#print axioms negative_support

end
end SharpSpan.Dyadic
