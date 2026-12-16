import ChowGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Frequencies for the distribution of an integral view of the fair cube. -/
namespace Chow
noncomputable section

variable {ι : Type} {d : ℕ}

def phase (p : ℕ) (B : Matrix ι (Fin d) ℤ) (a : Vec d) (i : ι) : ℝ :=
  2 * Real.pi * liftW B (fun j => (a j : ℝ) / (p : ℝ)) i

def cf [Fintype ι] (p : ℕ) (B : Matrix ι (Fin d) ℤ) (a : Vec d) : ℝ :=
  ∏ i, Real.cos (phase p B a i)

end
end Chow
