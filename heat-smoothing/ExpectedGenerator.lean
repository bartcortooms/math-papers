import ExpectedHeat

/-! Pairing and generator norm on real sign cubes. -/
namespace HeatCube
noncomputable section

def generator {n : ℕ} (f : Point n → ℝ) (x : Point n) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * coeff f S * walsh S x

def decay (p : ℝ) (d : ℕ) : ℝ :=
  (p - 1) * d / (256 * p ^ 2 * ((Nat.log 2 d : ℝ) + 1)^2)

def PairingBound : Prop :=
  ∀ (n d : ℕ) (p : ℝ) (f : Point n → ℝ), 1 ≤ d → 2 ≤ p → tail d f →
    decay p d * moment p f ≤ mean (fun x => |f x| ^ (p - 2) * f x * generator f x)

def GeneratorBound : Prop :=
  ∀ (n d : ℕ) (p : ℝ) (f : Point n → ℝ), 1 ≤ d → 2 ≤ p → tail d f →
    decay p d * moment p f ^ (1 / p) ≤ moment p (generator f) ^ (1 / p)
end
end HeatCube
