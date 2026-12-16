import DLeadingTarget

/-! The terminal score, including the cost of the digital features. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Digital (d : ℕ) (p w : Cube ι → ℝ) (M : ℕ) : Prop :=
  ∃ (θ : Type) (_ : Fintype θ) (_ : DecidableEq θ)
    (V b : θ → ℝ) (Z : Cube ι → θ → ℤ) (R : Cube ι → ℝ),
    (∀ i, 1 ≤ b i) ∧ (∀ x i, |(Z x i:ℝ)| ≤ b i) ∧
    ((Fintype.card θ:ℝ)+1)^(Fintype.card θ) ≤ (2:ℝ)^M ∧
    (∏ i, b i) ≤ (2:ℝ)^M ∧
    (∀ i, Poly d (fun x => (Z x i:ℝ))) ∧ Poly d R ∧
    ms R ≤ (2:ℝ)^M ∧
    ∀ x, w x ≠ 0 → p x = R x + ∑ i, (Z x i:ℝ) * V i

def DigitalCost : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ a ≥ 1, a ≤ (2*d+1)*4 ∧ ∀ B D r m N : ℕ,
    1000 ≤ B → B+3 ≤ D → r ≤ (B+1)^d → m ≤ r → N ≤ (B+1)^d + m*(2*(D+1)) →
    let L := (2:ℝ)^(expcost a B D)
    let T := ((D+1:ℕ):ℝ)^(10000*(D+1))
    let A := rangeBound r
    ((N:ℝ)+1)^N ≤ L ∧ (A^(2*(D+1))*T)^m ≤ L ∧
      2*(2:ℝ)^B + 2*(m:ℝ)^2 * (A^2*T) ≤ L

def Digitize : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ a ≥ 1, a ≤ (2*d+1)*4 ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B D : ℕ)
    (H : Finset ι) (F : Finset (Finset ι)) (p w q r : Cube ι → ℝ)
    (P : Cube ι → Prop) (Y : Frame H F w D P),
    1000 ≤ B → B+3 ≤ D → Tuned d 1 B D H Y.S p (mask w P) q r →
    Generates d 1 H F q →
    Digital d p (mask w P) (expcost a B D)

def DigitalTest : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d M : ℕ) (p w : Cube ι → ℝ),
    2 ≤ M → wt w → err M ≤ high p w → Digital d p w M → Test d p w (60*M)

end
end Chow.Deg
