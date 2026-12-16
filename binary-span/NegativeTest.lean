import SharpSpan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The hyperplane test after Lemma 7. A sample is a uniform binary
functional. Each nonconstant Fourier term vanishes by a translation
of the functional, even if the full family of columns is dependent.
-/

namespace SharpSpan
open Finset
noncomputable section

def dualFintype (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    Fintype (Module.Dual (ZMod 2) W) := by
  classical
  refine Fintype.ofInjective (fun f : Module.Dual (ZMod 2) W => fun v : W => f v) ?_
  exact fun _ _ h => LinearMap.ext (congrFun h)

variable {α W : Type} [AddCommGroup W] [Module (ZMod 2) W]

def zeroBit (cols : α → W) (i : α) (f : Module.Dual (ZMod 2) W) : Bool :=
  decide (f (cols i) = 0)

theorem zeroBit_affine (cols : α → W) (i : α) (f : Module.Dual (ZMod 2) W) :
    zeroBit cols i f = decide (Module.Dual.eval (ZMod 2) W (cols i) f + 1 = 1) := by
  simp [zeroBit]

theorem span_zero (cols : α → W) (f : Module.Dual (ZMod 2) W) (x : Finset α)
    {u : W} (hx : ∀ i ∈ x, zeroBit cols i f = true)
    (hu : u ∈ Submodule.span (ZMod 2) (cols '' (x : Set α))) : f u = 0 := by
  have sub : Submodule.span (ZMod 2) (cols '' (x : Set α)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (of_decide_eq_true (hx i hi))
  exact LinearMap.mem_ker.mp (sub hu)

private def binarySign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private theorem binarySign_add (a b : ZMod 2) :
    binarySign (a+b) = binarySign a * binarySign b := by
  have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have two : (1:ZMod 2) + 1 = 0 := by decide
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [binarySign, two]

private theorem binarySign_prod (cols : α → W) (s : Finset α) (f : Module.Dual (ZMod 2) W) :
    (∏ i ∈ s, binarySign (f (cols i))) = binarySign (f (∑ i ∈ s, cols i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binarySign]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, map_add, binarySign_add, ih]

variable [Fintype (Module.Dual (ZMod 2) W)]

private theorem binarySign_vanish {u : W} (hu : u ≠ 0) :
    (∑ f : Module.Dual (ZMod 2) W, binarySign (f u)) = 0 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hu
  have shift : (∑ f : Module.Dual (ZMod 2) W, binarySign ((f+g) u)) =
      ∑ f : Module.Dual (ZMod 2) W, binarySign (f u) :=
    Fintype.sum_equiv (Equiv.addRight g) _ _ (fun _ => rfl)
  have one : binarySign 1 = -1 := by simp [binarySign]
  simp only [LinearMap.add_apply, binarySign_add, hg, one, mul_neg_one, sum_neg_distrib] at shift
  linarith

theorem dual_half {u : W} (hu : u ≠ 0) :
    (∑ f : Module.Dual (ZMod 2) W,
      if f u = 0 then 1 / (Fintype.card (Module.Dual (ZMod 2) W) : ℝ) else 0) = 1/2 := by
  let n := (Fintype.card (Module.Dual (ZMod 2) W) : ℝ)
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ = ∑ f : Module.Dual (ZMod 2) W, (1/(2*n) + (1/(2*n)) * binarySign (f u)) := by
      apply sum_congr rfl
      intro f _
      change (if f u = 0 then 1/n else 0) = _
      by_cases h : f u = 0 <;> simp [binarySign,h]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, binarySign_vanish hu, mul_zero, add_zero, sum_const,
        card_univ,nsmul_eq_mul]
      change n * (1/(2*n)) = 1/2
      field_simp

/-- Vanishing of all short nonempty column sums is forbidden. This
suffices for the joint law of all small projections of the zero tests. -/
theorem negative_local (cols : α → W) {k : ℕ}
    (good : ∀ s : Finset α, s.Nonempty → s.card ≤ k → (∑ i ∈ s, cols i) ≠ 0) :
    LocalProduct (fun _ => 1 / (Fintype.card (Module.Dual (ZMod 2) W) : ℝ))
      (zeroBit cols) (1/2) k := by
  classical
  intro s hs u
  let n := (Fintype.card (Module.Dual (ZMod 2) W) : ℝ)
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let m := fun i => (1-1/2:ℝ) * u i false + (1/2:ℝ) * u i true
  let a := fun i => (u i true - u i false) / 2
  have step (i : α) (f : Module.Dual (ZMod 2) W) :
      u i (zeroBit cols i f) = a i * binarySign (f (cols i)) + m i := by
    by_cases h : f (cols i) = 0 <;> simp [zeroBit,binarySign,h,m,a] <;> ring
  calc
    _ = ∑ f : Module.Dual (ZMod 2) W, 1/n * ∑ t ∈ s.powerset,
          (∏ i ∈ t, a i * binarySign (f (cols i))) * ∏ i ∈ s \ t, m i := by
      apply sum_congr rfl
      intro f _
      rw [← prod_add (fun i => a i * binarySign (f (cols i))) m s]
      exact congrArg (fun z => 1/n * z) (prod_congr rfl (fun i _ => step i f))
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm, sum_eq_single_of_mem ∅ (empty_mem_powerset s)]
      · simp only [prod_empty,sdiff_empty,one_mul,sum_const,card_univ,nsmul_eq_mul]
        change n * (1/n * ∏ i ∈ s, m i) = ∏ i ∈ s, m i
        rw [← mul_assoc, mul_one_div, div_self pos.ne', one_mul]
      · intro t ht hne
        have nz := good t (nonempty_iff_ne_empty.mpr hne)
          ((card_le_card (mem_powerset.mp ht)).trans hs)
        calc
          _ = (1/n * (∏ i ∈ t, a i) * (∏ i ∈ s \ t, m i)) *
              ∑ f : Module.Dual (ZMod 2) W, binarySign (f (∑ i ∈ t, cols i)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro f _
            rw [prod_mul_distrib,binarySign_prod]
            ring
          _ = 0 := by rw [binarySign_vanish nz,mul_zero]

#print axioms negative_local
#print axioms dual_half
#print axioms span_zero

end
end SharpSpan
