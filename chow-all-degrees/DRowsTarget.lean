import DRecTarget

/-! Row sets for the span selection and interpolation. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [DecidableEq ι]

def monos (H : Finset ι) (d : ℕ) : Finset (Finset ι) :=
  H.powerset.filter (fun S => S.card ≤ d)

def mixed (H K : Finset ι) : Finset (Finset ι) :=
  (monos K 2).filter (fun S => (S \ H).card ≤ 1)

def form (F : Finset (Finset ι)) (a : ↥F → ℝ) (x : Cube ι) : ℝ :=
  ∑ j : ↥F, a j * chi j x

def freeRows (F : Finset (Finset ι)) (S : Finset (Cube ι)) : Prop :=
  ∀ x ∈ S, ∃ a : ↥F → ℝ, form F a x ≠ 0 ∧ ∀ z ∈ S, z ≠ x → form F a z = 0

def rangeBound (r : ℕ) : ℝ := (2:ℝ)^((r+1)^2)

variable [Fintype ι]

def Ready (H : Finset ι) (F : Finset (Finset ι)) (w : Cube ι → ℝ) (D k : ℕ) : Prop :=
  ∃ S : Finset (Cube ι), freeRows F S ∧ F.card ≤ S.card + k ∧
    ∀ x ∈ S, err D ≤ cond H w x

def keep (H : Finset ι) (w : Cube ι → ℝ) (D : ℕ) (x : Cube ι) : Prop :=
  err D ≤ cond H w x

def mask (w : Cube ι → ℝ) (P : Cube ι → Prop) (x : Cube ι) : ℝ :=
  if P x then w x else 0

structure Frame (H : Finset ι) (F : Finset (Finset ι)) (w : Cube ι → ℝ)
    (D : ℕ) (P : Cube ι → Prop) where
  S : Finset (Cube ι)
  count : S.card ≤ F.card
  good : ∀ x ∈ S, err D ≤ cond H w x
  num : ↥S → Cube ι → ℤ
  den : ↥S → ℝ
  denom : ∀ i, 1 ≤ |den i|
  bound : ∀ i x, |(num i x:ℝ)| ≤ rangeBound F.card
  poly : ∀ s : ℕ, (∀ M ∈ F, M.card ≤ s) → ∀ i, Poly s (fun x => (num i x:ℝ))
  interp : ∀ x, P x → ∀ M ∈ F, chi M x = ∑ i : ↥S, ((num i x:ℝ) / den i) * chi M i

def Rows : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Finset ι) (F : Finset (Finset ι))
    (w : Cube ι → ℝ) (D D' k : ℕ), D ≤ D' → Ready H F w D k →
      Nonempty (Frame H F w D (keep H w D')) ∨
      ∃ k' < k, Ready H F w D' k'

def FullRows : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Finset ι) (F : Finset (Finset ι))
    (w : Cube ι → ℝ) (D : ℕ), Ready H F w D 0 →
      Nonempty (Frame H F w D (fun _ => True))

def AffineStart : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Finset ι) (w : Cube ι → ℝ)
    (U : ℕ), wt w → Diffuse w U → Ready H (monos H 1) w (6*U) 0

def MixedStart : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H K : Finset ι) (w : Cube ι → ℝ)
    (U B : ℕ), wt w → H ⊆ K → H.card ≤ U → 1000 ≤ U → 6*U+1 ≤ B →
    Ready H (monos H 1) w (6*U) 0 → Ready K (mixed H K) w B (U^4)

end
end Chow.Deg
