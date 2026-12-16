import ChowTargets

namespace Chow
noncomputable section

def modulus (L : ℕ) : ℕ := 2^(10*L)
def Grid : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ),
    1000 ≤ L → d ≤ L → small B L →
    let p := modulus L
    ∃ F : Finset (Vec d),
      (∀ a ∈ F, ∀ j, 0 ≤ a j ∧ a j < (p:ℤ)) ∧
      (∀ a ∈ F, ∀ b ∈ F, (∀ j, |(a j:ℝ) - (b j:ℝ)| * (10 * (L:ℝ)) ≤ (p:ℝ)) →
        energy (liftW B (fun j => ((a j:ℝ) - (b j:ℝ)) / (p:ℝ))) ≤ (L:ℝ)^10) ∧
      (∀ y, prob (fun x => view B x = y) ≤ ((F.card:ℝ) + 1) / (p:ℝ)^d)

end
end Chow

