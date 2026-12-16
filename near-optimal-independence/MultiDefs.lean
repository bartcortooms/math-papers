import TransferCert
import TransferForm

/-! Common trees can stop once every member has a short individual
tree. The reduced formula has one fewer conjunction layer. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [DecidableEq ι]

inductive Common (l : List (Fn ι)) (r : ℕ) : Bits ι → Finset ι → ℕ → Prop where
  | leaf {x S t} (ok : ∀ g ∈ l, Easy g x S r) : Common l r x S t
  | query {x S t} (i : ι) (hi : i ∈ S)
      (next : ∀ b : Bool, Common l r (setBit x i b) (S.erase i) t) :
      Common l r x S (t+1)

open scoped Classical in
def manyBad (l : List (Fn ι)) (r t : ℕ) (x : Bits ι) (S : Finset ι) : ℝ :=
  if Common l r x S t then 0 else 1

def multiP (w : ℕ) : ℝ := 1/(1024*(w:ℝ))

def multiSurvival (d w r : ℕ) : ℝ := multiP w * (multiP r)^(d-1)

def HasZero (f : Fn ι) (w : ℕ) : Prop :=
  (∀ x, f x = 0 ∨ f x = 1) ∧ Certificates f w 0

def MultiSwitch : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (l : List (Fn α)) {w r : ℕ},
    1 ≤ w → 1 ≤ r → l.length ≤ 2^r → (∀ g ∈ l, HasZero g w) → ∀ t : ℕ,
    (∑ x, fair α * ∑ S, mask (multiP w) S * manyBad l r t x S) ≤ 2*(1/2:ℝ)^t

def MultiRisk : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {d n r u : ℕ} {f : Fn α},
    1 ≤ d → 1 ≤ r → 1 ≤ u → n ≤ 2^r → Form d n f →
      risk f (4^d*u) (multiSurvival d 1 r) ≤ (d:ℝ)*(2*(1/2:ℝ)^u)
end
end CircuitTransfer
