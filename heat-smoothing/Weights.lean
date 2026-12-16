import Fourier
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# Generating functions for random erasures

Sections 2 and 3 of the heat-smoothing paper. The set `T` contains the retained
indices. `wδ` is its product law, and `nuδ` groups the signed masses `μ S` by
the size of `S ∩ T`. Equation (5) (`gen`) identifies their generating function.
Comparing coefficients when `δ` is halved gives the recurrence in Lemma 3.
All polynomial identities here hold for arbitrary real arguments.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 2, definition preceding Lemma 2 (`erasure`). For `δ ∈ [0,1]` this
is the probability of retaining exactly the indices in `T`. -/
def wδ (δ : ℝ) (T : Finset (Fin n)) : ℝ := δ ^ T.card * (1 - δ) ^ Tᶜ.card

/-- Section 2, Lemma 2 (`erasure`), auxiliary sign check for averaging the
restriction estimates over retained sets. -/
lemma wδ_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (T : Finset (Fin n)) : 0 ≤ wδ δ T :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Section 2, auxiliary product identity for Lemma 2 (`erasure`) and (5)
(`gen`). Each retained index contributes `a i` and each erased index contributes
one. Expanding the independent factors gives the sum over sets. -/
lemma sum_w_prod (δ : ℝ) (a : Fin n → ℝ) :
    ∑ T : Finset (Fin n), wδ δ T * ∏ i ∈ T, a i = ∏ i, (δ * a i + (1 - δ)) := by
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro T _
  unfold wδ
  rw [prod_mul_distrib, prod_const, prod_const]
  ring

/-- Section 2, Lemma 2 (`erasure`), normalization of the law of `T`. -/
lemma sum_w (δ : ℝ) : ∑ T : Finset (Fin n), wδ δ T = 1 := by
  simpa using sum_w_prod (n := n) δ (fun _ => 1)

/-- Section 2, equation (5) (`gen`) for a single set `S`. Only indices in
`S` affect the count. At `z = 3` this is the last averaging step of Lemma 2. -/
lemma sum_w_pow (δ z : ℝ) (S : Finset (Fin n)) :
    ∑ T : Finset (Fin n), wδ δ T * z ^ (S ∩ T).card = (1 - δ + δ * z) ^ S.card := by
  have productLaw := sum_w_prod (n := n) δ (fun i => if i ∈ S then z else 1)
  have retainedPower : ∀ T : Finset (Fin n), ∏ i ∈ T, (if i ∈ S then z else 1) = z ^ (S ∩ T).card := by
    intro T
    rw [Finset.prod_ite_mem, prod_const, inter_comm]
  simp_rw [retainedPower] at productLaw
  rw [productLaw]
  have factor : ∀ i : Fin n, δ * (if i ∈ S then z else 1) + (1 - δ) =
      if i ∈ S then (1 - δ + δ * z) else 1 := by
    intro i
    split_ifs <;> ring
  simp_rw [factor]
  rw [Fintype.prod_ite_mem, prod_const]

/-- Section 3, auxiliary to Lemma 3 (`thin`). The recurrence for `nuδ` follows
from equality of generating functions. Apply Mathlib's `Polynomial.funext` to
their difference and read off each coefficient. -/
lemma pip (N : ℕ) (c : ℕ → ℝ) (h : ∀ z : ℝ, ∑ l ∈ range N, c l * z ^ l = 0) :
    ∀ l < N, c l = 0 := by
  intro l hl
  have hP : (∑ l ∈ range N, Polynomial.monomial l (c l) : Polynomial ℝ) = 0 := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, Polynomial.eval_zero]
    exact h z
  have coeff_eq := congrArg (fun Q : Polynomial ℝ => Q.coeff l) hP
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at coeff_eq
  simpa [hl] using coeff_eq

/-- Section 2, definition preceding Lemma 2 (`erasure`). For each retained set
`T`, sum `μ S` over the sets `S` with exactly `l` retained indices, then average
over `T`. The measure `μ` is arbitrary until the Fourier application in `Link`. -/
def nuδ (μ : Finset (Fin n) → ℝ) (δ : ℝ) (l : ℕ) : ℝ :=
  ∑ T : Finset (Fin n), wδ δ T * ∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0

/-- Section 2, auxiliary to (5) (`gen`). Every intersection count occurs in
the summation range `0,…,n`. -/
lemma card_lt (U : Finset (Fin n)) : U.card < n + 1 := by
  simpa using Nat.lt_succ_of_le (card_le_univ U)

/-- Section 2, first equality of (5) (`gen`). Sum the single-set identity
against the signed measure `μ` to obtain the generating function of `nuδ`. -/
lemma nu_gen (μ : Finset (Fin n) → ℝ) (δ z : ℝ) :
    ∑ l ∈ range (n + 1), nuδ μ δ l * z ^ l =
      ∑ S : Finset (Fin n), μ S * (1 - δ + δ * z) ^ S.card := by
  -- For a fixed pair of sets the intersection size selects one power of z.
  have selectLevel : ∀ T S : Finset (Fin n),
      ∑ l ∈ range (n + 1), (if (S ∩ T).card = l then μ S else 0) * z ^ l =
        μ S * z ^ (S ∩ T).card := by
    intro T S
    rw [sum_eq_single_of_mem (S ∩ T).card (mem_range.mpr (card_lt _))]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
  unfold nuδ
  simp_rw [sum_mul, mul_assoc, sum_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  -- Sum over levels before taking the expectation over T.
  have groupBySet : ∀ T : Finset (Fin n),
      ∑ l ∈ range (n + 1), ∑ S : Finset (Fin n), (if (S ∩ T).card = l then μ S else 0) * z ^ l =
        ∑ S : Finset (Fin n), μ S * z ^ (S ∩ T).card := by
    intro T
    rw [sum_comm]
    exact sum_congr rfl fun S _ => selectLevel T S
  simp_rw [groupBySet, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_w_pow, mul_sum]
  exact sum_congr rfl (by intros; ring)

/-- Section 2, specialization of (5) (`gen`) at `z = 0`. For the Fourier
measure this identifies the mass at zero with the noise pairing. -/
lemma nu_zero (μ : Finset (Fin n) → ℝ) (δ : ℝ) :
    nuδ μ δ 0 = ∑ S : Finset (Fin n), μ S * (1 - δ) ^ S.card := by
  simpa [sum_range_succ'] using nu_gen μ δ 0

/-- Section 3, support hypothesis of Lemma 3 (`thin`). Retaining every
index groups the original masses by cardinality, preserving the initial tail. -/
lemma nu_one (μ : Finset (Fin n) → ℝ) (l : ℕ) :
    nuδ μ 1 l = ∑ S : Finset (Fin n), if S.card = l then μ S else 0 := by
  unfold nuδ
  rw [sum_eq_single_of_mem (univ : Finset (Fin n)) (mem_univ _)]
  · simp [wδ]
  · intro T _ hT
    have : Tᶜ.card ≠ 0 := by
      rw [Ne, card_eq_zero, compl_eq_empty_iff]
      exact hT
    simp [wδ, this]

/-- Section 3, auxiliary to Lemma 3 (`thin`). This is Mathlib's `add_pow`
with the zero coefficients above `l` included up to level `n`. -/
lemma choose_sum {l : ℕ} (hl : l ≤ n) (w : ℝ) :
    (∑ i ∈ range (n + 1), w ^ i * (l.choose i : ℝ)) = (1 + w) ^ l := by
  rw [add_comm (1 : ℝ), add_pow]
  simp only [one_pow, mul_one]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hl))
  intro i _ hi
  have hli : l + 1 ≤ i := not_lt.mp (mt mem_range.mpr hi)
  simp [Nat.choose_eq_zero_of_lt hli]

/-- Section 3, recurrence for the application of Lemma 3 (`thin`) in (6)
(`decay`). The substitution `z ↦ (1+z)/2` in (5) halves `δ`. Its coefficients
give exactly the binomial transition probabilities. -/
lemma nu_step (μ : Finset (Fin n) → ℝ) (δ : ℝ) :
    ∀ i < n + 1, nuδ μ (δ / 2) i =
      ∑ l ∈ range (n + 1), nuδ μ δ l * (l.choose i : ℝ) / 2 ^ l := by
  -- It suffices to show that the difference has zero generating function.
  intro i hi
  apply sub_eq_zero.mp
  refine pip (n + 1) (fun r => nuδ μ (δ / 2) r -
    ∑ l ∈ range (n + 1), nuδ μ δ l * (l.choose r : ℝ) / 2 ^ l) ?_ i hi
  intro z
  simp_rw [sub_mul]
  rw [sum_sub_distrib, sub_eq_zero, nu_gen]
  simp_rw [sum_mul]
  rw [sum_comm]
  have binomialRow : ∀ l ∈ range (n + 1), ∑ i ∈ range (n + 1),
      nuδ μ δ l * (l.choose i : ℝ) / 2 ^ l * z ^ i = nuδ μ δ l * ((1 + z) / 2) ^ l := by
    intro l hl
    rw [div_pow, ← choose_sum (mem_range_succ_iff.mp hl) z, sum_div, mul_sum]
    exact sum_congr rfl (by intros; ring)
  rw [sum_congr rfl binomialRow, nu_gen]
  apply sum_congr rfl
  intro S _
  congr 2
  ring

end
end HeatCube
