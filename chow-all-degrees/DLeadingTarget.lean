import DStageTarget

/-! Projection operators on formal coefficient arrays. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def highest (t : ℕ) (K : Finset ι) (q : Cube ι → ℝ) :=
  expansion (fun M => if (M \ K).card = t then mom q M else 0)

def purePart (t : ℕ) (K : Finset ι) (q : Cube ι → ℝ) :=
  expansion (fun M => if M.card = t ∧ Disjoint M K then mom q M else 0)

def fiber (H : Finset ι) (q : Cube ι → ℝ) (x y : Cube ι) : ℝ := q (mix H x y)

def Leading : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d t D : ℕ)
    (H K : Finset ι) (F : Finset (Finset ι)) (q w : Cube ι → ℝ)
    (P : Cube ι → Prop) (Y : Frame H F w D P),
    1 ≤ t → H ⊆ K → Poly d q → TailDeg t H q → Generates d t H F q →
    ∀ x, P x → highest t K q x =
      ∑ i : ↥Y.S, ((Y.num i x:ℝ) / Y.den i) * purePart t K (fiber H q i) x

def FiberPoly : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d t : ℕ) (H : Finset ι) (q : Cube ι → ℝ),
    Poly d q → TailDeg t H q → ∀ x, Poly t (fiber H q x)

def DropTop : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d t : ℕ)
    (H K : Finset ι) (q : Cube ι → ℝ),
    1 ≤ t → H ⊆ K → Poly d q → TailDeg t H q →
    let q' := fun x => q x - highest t K q x
    Poly d q' ∧ TailDeg t H q' ∧ TailDeg (t-1) K q'

def LinearPart : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (H : Finset ι) (q : Cube ι → ℝ),
   Poly d q → TailDeg 1 H q →
   (∀ x, q x = (∑ S ∈ monos H d, mom q S * chi S x) + highest 1 H q x) ∧
   ∀ x, ∃ (a : ι → ℝ) (c : ℝ), (∀ y, fiber H q x y = c + lin a y) ∧
     ∀ y, purePart 1 H (fiber H q x) y = lin a y

end
end Chow.Deg
