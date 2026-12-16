import TransferFinite

/-! Common definitions for the error-dependent exact transfer.
The spectrum of the selected function is taken in x. The remaining
variable v will itself be viewed as an input to a Walsh polynomial. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

def upperSets (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) : Finset (Finset ι) :=
  univ.filter (fun S : Finset ι => j ≤ S.card)

def tailSq (j : ℕ) (g : Fn ι) : ℝ := ∑ S ∈ upperSets ι j, (hat g S)^2

def chosen (pick f : I → Fn ι) (v : Bits ι) : Fn ι :=
  fun x => ∑ i, pick i x * f i (shift x v)

def spec (pick p : I → Fn ι) (S : Finset ι) : Fn ι :=
  fun v => hat (chosen pick p v) S

def chosenMark (pick p : I → Fn ι) (A : Finset ι) (b : ℕ) : Fn ι :=
  fun x => ∑ i, pick i x * marked (p i) A b x

def FirstPick [LinearOrder I] (pick f : I → Fn ι) : Prop :=
  ∀ i x, pick i x = 1 ↔ f i x = 1 ∧ ∀ j, j < i → f j x = 0

def Gain (j l : ℕ) (pick f : I → Fn ι) : Prop :=
  ∀ v, tailSq j (chosen pick f v) ≤ Real.exp (-192*(l:ℝ))

def topCoeff (T g : Fn ι) (J j : ℕ) : Finset ι → ℝ :=
  ReviewMask.high j (coeff T g J)

end
end CircuitTransfer
