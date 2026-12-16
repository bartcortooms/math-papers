import UniformMap
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The seeded matrix in the embedding lemma. Intersecting codewords
make every nonzero dual test depend on at least one seed coordinate.
Thus evaluation on any nonzero vector is surjective in the seed.
-/
namespace SharpSpan
open Finset
noncomputable section

variable {α I J : Type}
variable (C : (α → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (B : I → J → ZMod 2)

def Intersecting :=
  ∀ x, x ≠ 0 → ∀ y, y ≠ 0 → ∃ i, C x i ≠ 0 ∧ C y i ≠ 0

def SeedCoverage :=
  ∀ x, x ≠ 0 → ∀ f : Module.Dual (ZMod 2) (J → ZMod 2), f ≠ 0 →
    ∃ i, C x i ≠ 0 ∧ f (B i) ≠ 0

def seedRows [DecidableEq α] (e : J ↪ α) (i : I) (j : J) : ZMod 2 :=
  C (Pi.single (e j) 1) i

theorem seed_coverage [DecidableEq α] [Fintype J] [DecidableEq J]
    (e : J ↪ α) (h : Intersecting C) : SeedCoverage C (seedRows C e) := by
  intro x hx f hf
  let a (j : J) := f (Pi.single j 1)
  have expand (z : J → ZMod 2) : f z = ∑ j, z j * a j := by
    have dec : (∑ j, z j • (Pi.single j 1 : J → ZMod 2)) = z := by
      funext k
      rw [sum_apply, sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    calc
      _ = f (∑ j, z j • (Pi.single j 1 : J → ZMod 2)) := congrArg f dec.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a]
  let y : α → ZMod 2 := ∑ j, a j • (Pi.single (e j) 1 : α → ZMod 2)
  have coord (k : J) : y (e k) = a k := by
    unfold y
    rw [sum_apply, sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (e.injective.ne (Ne.symm hj))]
    · simp
  have hy : y ≠ 0 := by
    intro eq
    apply hf
    apply LinearMap.ext
    intro z
    have az (k : J) : a k = 0 := by rw [← coord, eq]; rfl
    simp [expand, az]
  obtain ⟨i, hi, hyi⟩ := h x hx y hy
  refine ⟨i, hi, ?_⟩
  have val : C y i = f (seedRows C e i) := by
    rw [expand]
    simp only [y, map_sum, map_smul, sum_apply, Pi.smul_apply, smul_eq_mul, seedRows]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  exact val ▸ hyi

variable [Fintype I]

def seedMap (s : I → ZMod 2) : (α → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) where
  toFun x := ∑ i, (s i * C x i) • B i
  map_add' x y := by
    simp only [map_add, Pi.add_apply, mul_add, add_smul, sum_add_distrib]
  map_smul' c x := by
    change (∑ i, (s i * C (c • x) i) • B i) = c • ∑ i, (s i * C x i) • B i
    simp only [map_smul, Pi.smul_apply, smul_sum, smul_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ => congrArg (fun z : ZMod 2 => z • B i) (mul_left_comm _ _ _)

theorem seed_kernel [DecidableEq I] [Fintype J] [DecidableEq J] (h : SeedCoverage C B) :
    ∀ x, x ≠ 0 → uniformMean (fun s => if seedMap C B s x = 0 then (1:ℝ) else 0)
      = 1/(Fintype.card (J → ZMod 2):ℝ) := by
  intro x hx
  let D : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun s => ∑ i, (s i * C x i) • B i
      map_add' := by
        intro s t
        simp only [Pi.add_apply, add_mul, add_smul, sum_add_distrib]
      map_smul' := by
        intro c s
        change (∑ i, ((c • s) i * C x i) • B i) = c • ∑ i, (s i * C x i) • B i
        simp only [Pi.smul_apply, smul_sum, smul_smul, smul_eq_mul, mul_assoc] }
  refine uniform_kernel D (map_add D) ?_
  by_contra hn
  rw [← LinearMap.range_eq_top, ← Ne, ← lt_top_iff_ne_top] at hn
  obtain ⟨f, hf, sub⟩ := (LinearMap.range D).exists_le_ker_of_lt_top hn
  obtain ⟨i, hi, hb⟩ := h x hx f hf
  have one : C x i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
  have single : D (Pi.single i 1) = B i := by
    change (∑ j, ((Pi.single i 1 : I → ZMod 2) j * C x j) • B j) = B i
    rw [sum_eq_single i]
    · simp [one]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact hb (LinearMap.mem_ker.mp (sub ⟨Pi.single i 1, single⟩))

#print axioms seed_coverage
#print axioms seed_kernel

end
end SharpSpan
