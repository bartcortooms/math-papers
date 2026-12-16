import Mathlib.Analysis.Complex.Exponential

/-!
# Signed measures under thinning

Section 3, Lemma 3 (`thin`) of the heat-smoothing paper. Row `ν j` represents
the signed measure σⱼ. The hypotheses and conclusion involve only finite sums
and real exponentials. `Weighted` gives the induction statement used in
`Thin.lean`, and `Thinning` gives the paper's bound at level zero.
-/

namespace HeatThinning
open Finset
noncomputable section

/-- Section 3, Lemma 3 (`thin`). The paper's `A_j(w)` is the generating function of
the absolute masses. At `w = 1` it gives total variation, at `w = 0` it gives `|ν j 0|`. -/
def M (n : ℕ) (ν : ℕ → ℕ → ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  ∑ l ∈ range (n+1), |ν j l| * w^l

/-- Section 3, Lemma 3 (`thin`). The hypotheses concern rows `0,…,J` and sums
over levels `0,…,n`. The masses may have either sign and need no normalization. -/
structure Data (n d J : ℕ) (B : ℝ) (ν : ℕ → ℕ → ℝ) : Prop where
  /-- Each of the `l` objects survives independently with probability `1/2`. -/
  step : ∀ j < J, ∀ i ≤ n, ν (j+1) i =
    ∑ l ∈ range (n+1), ν j l * (l.choose i : ℝ) / 2^l
  /-- The total variation bound holds at every step, including step zero. -/
  total : ∀ j ≤ J, M n ν j 1 ≤ Real.exp (B / 2^j)
  /-- The initial measure vanishes below level `d`. -/
  tail : ∀ i < d, ν 0 i = 0

/-- Section 3, auxiliary strengthening of Lemma 3 (`thin`). This tracks every
weight `w ∈ [0,1]` at every step `j` so the proof can induct forward in `j`. -/
def Weighted : Prop :=
  ∀ (n d J : ℕ) (B : ℝ) (ν : ℕ → ℕ → ℝ), Data n d J B ν →
    ∀ j ≤ J, ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      M n ν j w ≤ Real.exp
        ((B * ((j : ℝ) + 1) - d * (1-w) / (1 + j * (1-w))) / 2^j)

/-- Section 3, Lemma 3 (`thin`). Bound the absolute mass at level zero after
`J` thinnings. Section 3 applies this estimate with `B = 2k` in (6) (`decay`). -/
def Thinning : Prop :=
  ∀ (n d J : ℕ) (B : ℝ) (ν : ℕ → ℕ → ℝ), Data n d J B ν →
    |ν J 0| ≤ Real.exp ((B * ((J : ℝ)+1) - d / ((J : ℝ)+1)) / 2^J)

end
end HeatThinning
