import SharpAssembleTarget

namespace Chow.Sharp
noncomputable section
open Finset Matrix
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

def bases (B : Matrix ι β ℤ) : Finset (Finset ι) :=
  (layers ι β).filter fun S => (stack (reals B) S).det ≠ 0

def zeroLaw (B : Matrix ι β ℤ) : ℝ :=
  prob fun x => ∀ j, (∑ i, B i j * zi (x i)) = 0

def bitFreq (p : ℕ) (u : β → ℤ) (a : β → Fin p) : ℝ :=
  phi 2 p (2 * ∑ j, u j * ((a j).val:ℤ))

def BitsAtom : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (B : Matrix ι β ℤ) (p : ℕ), 0 < p →
    (p:ℝ)^(Fintype.card β) * zeroLaw B ≤ ∑ a : β → Fin p, ∏ i, bitFreq p (B i) a

def BitsStack : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (B : Matrix β β ℤ) (r : β → ℕ),
    B.det ≠ 0 →
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
     (∏ i, ((r i:ℝ)+1)) * (∑ a : β → Fin p, ∏ i, (bitFreq p (B i) a)^(2*r i))^2 ≤
        (p:ℝ)^(2*Fintype.card β)

def ZeroAtom : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (B : Matrix ι β ℤ),
    ((bases B).card:ℝ) * (zeroLaw B)^2 ≤ (2:ℝ)^(4*Fintype.card β)

end
end Chow.Sharp
