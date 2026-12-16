import ShortCount
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Sum

/-!
The restriction in Lemma 8. The middle coordinates, corrected for
the two pinned blocks, give a linear projection to the original span
problem. In the converse direction we exhibit sums of the pinned
columns that cancel the extra blocks.
-/

namespace SharpSpan
open Finset
noncomputable section

abbrev PinIdx (α I J : Type) := α ⊕ ((I × ZMod 2) ⊕ (J × ZMod 2))
abbrev PinRows (I J : Type) := (I → ZMod 2) × (J → ZMod 2) × (J → ZMod 2)

def pinTarget (I J : Type) : PinRows I J := (0, 0, 1)

variable {α I J : Type} [DecidableEq α] [DecidableEq I] [DecidableEq J]

def pinCols (C : (α → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (B : I → J → ZMod 2) :
    PinIdx α I J → PinRows I J
  | .inl a => (C (shortInc {a}), 0, 0)
  | .inr (.inl (i,b)) => (shortInc {i}, b • B i, 0)
  | .inr (.inr (j,b)) => (0, b • shortInc {j}, shortInc {j})

def pinOn (s : I → ZMod 2) (u : J → ZMod 2) (S : Finset α) :
    PinIdx α I J → Bool
  | .inl a => decide (a ∈ S)
  | .inr (.inl (i,b)) => decide (b = s i)
  | .inr (.inr (j,b)) => decide (b = u j)

variable [Fintype α] [Fintype I] [Fintype J]

def pinInput (s : I → ZMod 2) (u : J → ZMod 2) (S : Finset α) :
    Finset (PinIdx α I J) :=
  univ.filter (fun k => pinOn s u S k = true)

private def pinProject (B : I → J → ZMod 2) (s : I → ZMod 2) (u : J → ZMod 2) :
    PinRows I J →ₗ[ZMod 2] (J → ZMod 2) where
  toFun x := (∑ i, (s i * x.1 i) • B i) - x.2.1 + u * x.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, sum_add_distrib]
    abel
  map_smul' a x := by
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit a with rfl | rfl <;> simp

private def pinMiddle (I J : Type) : (J → ZMod 2) →ₗ[ZMod 2] PinRows I J where
  toFun q := (0, q, 0)
  map_add' x y := by simp
  map_smul' a x := by simp

variable (C : (α → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (B : I → J → ZMod 2)
    (s : I → ZMod 2) (u : J → ZMod 2) (S : Finset α)

private theorem pin_first (p : I → ZMod 2) :
    (p, ∑ i, (s i * p i) • B i, (0 : J → ZMod 2)) ∈
      Submodule.span (ZMod 2) (pinCols C B '' (pinInput s u S : Set (PinIdx α I J))) := by
  have eq : (∑ i, p i • pinCols C B (.inr (.inl (i, s i)))) =
      (p, ∑ i, (s i * p i) • B i, (0 : J → ZMod 2)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp [Prod.fst_sum, pinCols, sum_apply, shortInc]
    · simp [Prod.fst_sum, Prod.snd_sum, pinCols, smul_smul, mul_comm]
    · simp [Prod.snd_sum, pinCols]
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨.inr (.inl (i,s i)), by simp [pinInput, pinOn], rfl⟩

private theorem pin_last :
    ((0 : I → ZMod 2), u, (1 : J → ZMod 2)) ∈
      Submodule.span (ZMod 2) (pinCols C B '' (pinInput s u S : Set (PinIdx α I J))) := by
  have eq : (∑ j, pinCols C B (.inr (.inr (j, u j)))) =
      ((0 : I → ZMod 2), u, (1 : J → ZMod 2)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum, pinCols]
    · funext j
      simp [Prod.fst_sum, Prod.snd_sum, pinCols, sum_apply, shortInc]
    · funext j
      simp [Prod.snd_sum, pinCols, sum_apply, shortInc]
  rw [← eq]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨.inr (.inr (j,u j)), by simp [pinInput, pinOn], rfl⟩

/-- Every pinning realizes exactly the span predicate of the corresponding
matrix. The identity requires no distributional or rank hypotheses. -/
theorem pin_span_iff (A : (α → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2))
    (hA : ∀ x, A x = ∑ i, (s i * C x i) • B i) :
    pinTarget I J ∈ Submodule.span (ZMod 2)
        (pinCols C B '' (pinInput s u S : Set (PinIdx α I J))) ↔
      u ∈ Submodule.span (ZMod 2) ((fun i => A (shortInc {i})) '' (S : Set α)) := by
  let M := Submodule.span (ZMod 2) (pinCols C B '' (pinInput s u S : Set (PinIdx α I J)))
  let N := Submodule.span (ZMod 2) ((fun i => A (shortInc {i})) '' (S : Set α))
  constructor
  · intro h
    have hproj : M ≤ N.comap (pinProject B s u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change pinProject B s u (pinCols C B a) ∈ N
      rcases a with a | (⟨i,b⟩ | ⟨j,b⟩)
      · have mem : A (shortInc {a}) ∈ N :=
          Submodule.subset_span ⟨a, by simpa [pinInput, pinOn] using ha, rfl⟩
        simpa [pinProject, pinCols, hA] using mem
      · have hb : b = s i := by simpa [pinInput, pinOn] using ha
        subst b
        simp [pinProject, pinCols, shortInc, mul_ite, ite_smul]
      · have hb : b = u j := by simpa [pinInput, pinOn] using ha
        subst b
        have eq : u * shortInc {j} = u j • shortInc {j} := by
          funext k
          by_cases hk : k = j <;> simp [shortInc, hk]
        simp [pinProject, pinCols, eq]
    have mem : pinProject B s u (pinTarget I J) ∈ N := hproj h
    simpa [pinProject, pinTarget] using mem
  · intro h
    have hmid : N ≤ M.comap (pinMiddle I J) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change pinMiddle I J (A (shortInc {a})) ∈ M
      have mem : pinCols C B (.inl a) ∈ M :=
        Submodule.subset_span ⟨.inl a, by simpa [pinInput, pinOn] using ha, rfl⟩
      change ((0 : I → ZMod 2), A (shortInc {a}), (0 : J → ZMod 2)) ∈ M
      simpa [pinCols, hA] using
        M.sub_mem (pin_first C B s u S (C (shortInc {a}))) mem
    have mem : pinMiddle I J u ∈ M := hmid h
    simpa [pinTarget, pinMiddle] using M.sub_mem (pin_last C B s u S) mem

#print axioms pin_span_iff

end
end SharpSpan
