import ChowInterfaces
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! Common finite notation for the leading-coefficient refinement. -/
namespace Chow.Sharp
noncomputable section
open Finset Matrix
open scoped Matrix

variable {ι β : Type} [Fintype ι] [Fintype β]

def layers (ι β : Type) [Fintype ι] [Fintype β] : Finset (Finset ι) :=
  Finset.powersetCard (Fintype.card β) (Finset.univ : Finset ι)

def enum (β : Type) [Fintype β] (S : Finset ι) (h : S.card = Fintype.card β) : β ≃ ↥S :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, h])

def stack (B : Matrix ι β ℝ) (S : Finset ι) : Matrix β β ℝ :=
  if h : S.card = Fintype.card β then
    B.submatrix (fun i => (enum β S h i).val) id else 0

def vol [DecidableEq β] (B : Matrix ι β ℝ) : ℝ := (Bᵀ * B).det

def reals (B : Matrix ι β ℤ) : Matrix ι β ℝ := B.map fun z => (z:ℝ)

def CB : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (A B : Matrix ι β ℝ),
    (Aᵀ * B).det = ∑ S ∈ layers ι β, (stack A S).det * (stack B S).det

def Hadamard : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A : Matrix β β ℝ),
    A.det^2 ≤ ∏ i, ∑ j, (A i j)^2

def SmallProjection : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ),
    1000 ≤ L → d ≤ L → basisRows B →
    prob (fun x => ∃ v : Row d, 1024 * (L:ℝ) * energy (liftW B v) <
       (eval (view B x) v)^2) ≤ err L / 4

end
end Chow.Sharp
