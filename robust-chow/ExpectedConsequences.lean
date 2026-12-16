import ExpectedChow

/-! Separate public statements for the lower bound with bounded competitors
and the integer approximation upper bound. No imports from the proofs. -/
namespace ExpectedChow
noncomputable section

def Lower : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let ι := Fin k → Bool
    ∃ (a : ι → ℝ) (g : (ι → Bool) → ℝ), (∀ x, |g x| ≤ 1) ∧
      let f : (ι → Bool) → ℝ := fun x => if (∑ i, a i * signBit (x i)) < 0 then -1 else 1
      let D := fun x => f x - g x
      4 ≤ (2:ℝ)^(2^k) * mean (fun x => |D x|) ∧
      (2:ℝ)^(k*2^k) * ((mean D)^2 + ∑ i, (mean (fun x => D x * signBit (x i)))^2) ≤
          16 * (2:ℝ)^k * (2:ℝ)^(2*2^k)

def IntegerApproximation : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) (L : ℕ), 1000 ≤ L →
    ∃ (w : ι → ℤ) (s : ℤ),
      (s:ℝ)^2 + (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 2) * (L:ℝ)^(250*L) ∧
      mean (fun x =>
        let f : ℝ := if (∑ i, a i * signBit (x i)) < t then -1 else 1
        let h : ℝ := if (∑ i, (w i:ℝ) * signBit (x i)) < (s:ℝ) then -1 else 1
        if f ≠ h then 1 else 0) ≤ 8 * (1 / (2:ℝ)^L)

end
end ExpectedChow
