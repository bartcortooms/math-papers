import ChowInterfaces

namespace Chow
noncomputable section

def Rounding : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (L : ℕ),
    1000 ≤ L → energy b ≤ (L:ℝ)^(200*L) →
    ∃ (w : ι → ℤ) (M : ℝ), 0 < M ∧
      (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 1) * (L:ℝ)^(250*L) ∧
      prob (fun x => 1 ≤ |lin b x - lin (fun i => (w i:ℝ)) x / M|) ≤ err L

def IntegerWeights : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) (L : ℕ),
    1000 ≤ L →
    ∃ (w : ι → ℤ) (s : ℤ),
      (s:ℝ)^2 + (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 2) * (L:ℝ)^(250*L) ∧
      prob (fun x => sgn (lin a x - t) ≠ sgn (lin (fun i => (w i:ℝ)) x - (s:ℝ))) ≤ 8 * err L

end
end Chow
