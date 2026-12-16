import SharpVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators

/-! Finite frequency estimates. The modulus p may be arbitrarily large. -/
namespace Chow.Sharp
noncomputable section
open Finset Matrix

def phase (p : ℕ) (u : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * (u : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)
def phi (N p : ℕ) (u : ℤ) : ℝ :=
  ‖(∑ k : Fin N, phase p (k.val * u)) / (N : ℂ)‖

variable {ι : Type} {d : ℕ}
def freq (b a : Vec d) : ℤ := ∑ j, b j * a j
def box (d K : ℕ) : Finset (Vec d) :=
  Finset.univ.image (fun a : Fin d → Fin (2*K+1) => fun j => ((a j).val:ℤ) - (K:ℤ))

def EvenMoment : Prop :=
  ∀ (N r p : ℕ), 2 ≤ N → Even N → 1 ≤ r → N * (2*r+2) < p →
    (N:ℝ)^2 * ((r:ℝ)+1) * (∑ j : Fin p, phi N p (j.val : ℤ) ^ (2*r)) ^ 2 ≤ 4 * (p:ℝ)^2

def GridAlias : Prop :=
  ∀ (d N K p : ℕ) (B : Matrix (Fin d) (Fin d) ℤ),
    0 < N → d ≤ N^2 → N^2 ≤ 4*d → 0 < p → 2*K*N ≤ p →
    (∀ i j, |B i j| ≤ 1) → B.det ≠ 0 → B.det.natAbs ∣ p →
    ∃ (R : Finset (Vec d)), R.card = B.det.natAbs ∧
      (∀ z ∈ R, ∀ j, |z j| ≤ (B.det.natAbs:ℤ)) ∧
      ∀ f : Vec d → ℝ, (∀ a, 0 ≤ f a) →
       (∑ a ∈ box d K, ∑ z ∈ R, f (fun j => (freq (B j) a + z j) % (p:ℤ))) ≤
        (2:ℝ)^(24*d) * ∑ b : Fin d → Fin p, f (fun j => ((b j).val:ℤ))

def GridStack : Prop :=
  ∀ (d N : ℕ) (B : Matrix (Fin d) (Fin d) ℤ) (r : Fin d → ℕ),
    2 ≤ N → Even N → d ≤ N^2 → N^2 ≤ 4*d →
    (∀ i j, |B i j| ≤ 1) → B.det ≠ 0 → (∀ j, 1 ≤ r j) →
    ∃ p₀ : ℕ, ∀ K p : ℕ, p₀ ≤ p → 0 < p → 2*K*N ≤ p → B.det.natAbs ∣ p →
     (detR B)^2 * (N:ℝ)^(2*d) * (∏ i, ((r i:ℝ)+1)) *
       (∑ a ∈ box d K, ∏ i, (phi N p (freq (B i) a)) ^ (2*(r i)))^2 ≤
        (2:ℝ)^(56*d) * (p:ℝ)^(2*d)

def ShiftBound : Prop :=
  ∀ (N r R : ℕ) (δ : ℝ), 0 < N → 0 < δ →
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → 0 < p → ∀ u z : ℤ, |z| ≤ (R:ℤ) →
     (phi N p u)^(2*r) ≤
       (phi N p ((u+z) % (p:ℤ)))^(2*r) + δ

def BridgeMoment : Prop :=
  ∀ (N r : ℕ), 2 ≤ N → Even N → 1 ≤ r →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ p : ℕ, N * (2*r+2) < p →
    (N:ℝ)^2 * ((r:ℝ)+1) *
      (∑ j : Fin p, ((phi N p (j.val:ℤ))^(2*r) + δ))^2 ≤ 16 * (p:ℝ)^2

end
end Chow.Sharp
