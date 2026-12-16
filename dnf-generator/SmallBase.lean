import DLGram

namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def fair (_ : α) : ℝ := 1/2

def biasAt (P : Bits α → ℝ) (D : ℕ) (t : ℝ) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card ≤ 2*D →
    |fc P fair (fun _ => 1) S| ≤ t^2

def budgetOf (a : Finset α → Finset α → ℝ) (d D w : ℕ) (u : ℝ) : Prop :=
  ∀ i : ℕ, (∑ A : Finset α, if A.card = i then
    ∑ S : Finset α, if d < S.card ∧ S.card ≤ D then (a A S)^2 else 0
    else 0) ≤ u^2 * (w.choose i : ℝ)

def envelope {m w : ℕ} (R : Rules α m w) (S : Finset α) : ℝ :=
  ∑ j : Fin m, |fc (law fair) fair (fun x => if R.win x = j then 1 else 0) S|

end
end DL
