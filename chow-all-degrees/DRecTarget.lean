import DPolyTarget

/-! The two numerical recurrences for the all-degree bound. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

def nextCost (r c U : ℕ) : ℕ :=
  if r = 2 then 2^(U^c) else Hierarchy.bits (r-1) (2^(U^c))

def OuterStep (r c : ℕ) : Prop :=
  ∀ j U : ℕ, 2^(c*(j+1)) ≤ U → AtMass (r+1) j U → AtMass (r+1) (j+1) (nextCost r c U)

def Outer : Prop :=
  (∀ r : ℕ, 2 ≤ r → ∃ c ≥ 10, OuterStep r c) →
    ∀ r : ℕ, 2 ≤ r → ∃ C L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      AtMass (r+1) (L+3) (Hierarchy.bits r (L+C) / 2)

def expcost (a B D : ℕ) : ℕ := B^a * D * (Nat.log 2 D + 1)
def step (h : ℕ → ℕ) (D : ℕ) : ℕ := 4 * h D + 4
def after (h : ℕ → ℕ) (B k : ℕ) : ℕ := (step h)^[k+1] (B+3)

def LogBound : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ c ≥ 1, c ≤ 4*(a+8)+2 ∧ ∀ B k : ℕ, 1000 ≤ B →
    after (expcost a B) B k ≤ 2^((Nat.log 2 B + k + 1)^c)

def IterateBound : Prop :=
  ∀ t a b d : ℕ, 1 ≤ t → 1 ≤ a → 1 ≤ b → 1 ≤ d →
   ∃ c ≥ 1, c ≤ 2*d+1 ∧ ∃ B₀ : ℕ,
   B₀ ≤ 2^25 + 100*t + Hierarchy.start (t+1) + a*b + 10 ∧ ∀ B : ℕ, B₀ ≤ B →
     let h := fun D => Hierarchy.bits t ((2^(a*D))^b)
     (∀ D : ℕ, B ≤ D → D ≤ h D) ∧
     after h B ((B+1)^d) ≤ Hierarchy.bits (t+1) (B^c)

end
end Chow.Deg
