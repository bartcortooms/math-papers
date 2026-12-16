import ChowInterfaces
import Mathlib.Data.Fintype.Powerset

/-! Independent interfaces for a finite obstruction to stronger robustness. -/
namespace Chow.Lower
noncomputable section
open Finset
variable {k : ℕ}

abbrev Word (k : ℕ) := Finset (Fin k)
abbrev Addr (k : ℕ) := Cube (Fin k)
def rank (S : Word k) : ℕ := ∑ i ∈ S, 2^i.val
def visit (S : Word k) : Prop := 2 ≤ S.card ∨ rank S = 1
def bank (J : Word k) : ℕ := ∑ S : Word k, if rank S ≤ rank J then S.card - 2 else 0
def wal (S : Word k) (u : Addr k) : ℝ := ∏ i ∈ S, bit (u i)
def lead (S : Word k) (x : Cube (Addr k)) : Prop :=
  0 < lin (wal S) x ∧ ∀ T : Word k, rank S < rank T → lin (wal T) x = 0

def Previous : Prop :=
  ∀ (k : ℕ) (J : Word k), 2 ≤ J.card →
    ∃ I : Word k, visit I ∧ rank I < rank J ∧ (I ∩ J).card + 1 = J.card ∧
      ∀ S : Word k, rank I < rank S → rank S ≤ rank J → 2 ≤ S.card → S = J

def Total : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ J : Word k, visit J ∧ k * 2^k ≤ 2 * bank J + 4 * 2^k

def Characters : Prop :=
  (∀ (k : ℕ) (I : Word k), ∃ x : Cube (Addr k), lead I x ∧ ∀ u, bit (x u) = wal I u) ∧
  ∀ (k : ℕ) (I J : Word k), rank I < rank J →
    let T := I ∩ J
    ∃ z : (↥T → Bool) → Cube (Addr k), (∀ v, lead J (z v)) ∧
      ∀ u, ((2:ℝ)^T.card - 1) * wal I u + (∑ v, bit (z v u)) = wal J u

def Separator : Prop :=
  ∀ k : ℕ, ∃ a : Addr k → ℝ, ∀ (S : Word k) (x : Cube (Addr k)), lead S x → 0 < lin a x

def Certified {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (c : Cube ι → ℕ)
    (y : ι → ℝ) : Prop :=
  (∀ x, c x ≠ 0 → 0 < lin a x) ∧ ∀ u, (∑ x, (c x : ℝ) * bit (x u)) = y u

def Chain : Prop :=
  ∀ (k : ℕ) (a : Addr k → ℝ), (∀ S x, lead S x → 0 < lin a x) →
    ∀ J : Word k, visit J → ∃ c : Cube (Addr k) → ℕ,
      Certified a c (wal J) ∧ 2^(bank J) ≤ ∑ x, c x

def Obstruction : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (a : Addr k → ℝ) (c : Cube (Addr k) → ℕ) (y : Addr k → ℝ),
      Certified a c y ∧ (∀ u, |y u| = 1) ∧
      2^(k*2^k) ≤ 2^(4*2^k) * (∑ x, c x)^2

def LowerChow : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (a : Addr k → ℝ) (g : Cube (Addr k) → ℝ), (∀ x, |g x| ≤ 1) ∧
      let D := fun x => sgn (lin a x) - g x
      4 ≤ (2:ℝ)^(2^k) * avg (fun x => |D x|) ∧
      (2:ℝ)^(k*2^k) * ((avg D)^2 + energy (corr D)) ≤
        16 * (2:ℝ)^k * (2:ℝ)^(2*2^k)

end
end Chow.Lower
