import Fourier
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The noise kernel and its Dirichlet form

Sections 2 and 4 of *Almost linear heat smoothing on the Hamming cube for exponents at least two*.
The kernel `K r` is a density relative to the uniform mean. Its Walsh expansion computes the
pairing in (5) (`gen`), and its product formula yields the stationary pair in (8) (`near`).
The last part proves the contraction used in the proof of (3) (`energy`).
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 4, (8) (`near`). The Walsh expansion of the density of the transition `T_r`
with respect to uniform measure on the second point. -/
def K (r : ℝ) (x y : Point n) : ℝ :=
  ∑ S : Finset (Fin n), r ^ S.card * (walsh S x * walsh S y)

/-- Section 4, auxiliary to (8). Each coordinate contributes the density of retaining
its sign with probability `r` and otherwise resampling it, when `0 ≤ r ≤ 1`. -/
lemma K_eq_prod (r : ℝ) (x y : Point n) :
    K r x y = ∏ i, (1 + r * (sgn (x i) * sgn (y i))) := by
  unfold K
  rw [← Finset.powerset_univ, Finset.prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [walsh_eq, walsh_eq, prod_mul_distrib, prod_const, prod_mul_distrib]

/-- Section 4, auxiliary to (8). Nonnegative transition weights allow the two-point
comparison (7) to be averaged over the pair. -/
lemma K_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x y : Point n) : 0 ≤ K r x y := by
  rw [K_eq_prod]
  apply prod_nonneg
  intro i _
  cases x i <;> cases y i <;> simp [sgn] <;> linarith

/-- Section 4, auxiliary to (8). Swapping the two points leaves the density fixed,
which gives reversibility for the Markov parameters. -/
lemma K_symm (r : ℝ) (x y : Point n) : K r x y = K r y x := by
  unfold K
  apply sum_congr rfl
  intro S _
  exact congrArg (fun z : ℝ => r ^ S.card * z) (mul_comm (walsh S x) (walsh S y))

/-- Section 4, auxiliary to (8). A row of `K r` has uniform mean one, since only
the empty Walsh character survives averaging over the second point. -/
lemma mean_K (r : ℝ) (x : Point n) : mean (fun y => K r x y) = 1 := by
  unfold K
  rw [mean_sum]
  simp_rw [mean_mul_left, mean_walsh]
  simp [walsh_empty]

/-- Section 4, auxiliary to (8). Symmetry gives column normalization and hence
stationarity of the uniform law. -/
lemma mean_K' (r : ℝ) (y : Point n) : mean (fun x => K r x y) = 1 := by
  simp_rw [K_symm r _ y]
  exact mean_K r y

/-- Section 4, auxiliary to (8). A function of the first point alone integrates
against the stationary pair to its uniform mean. -/
lemma K_left (r : ℝ) (F : Point n → ℝ) :
    mean (fun x => mean fun y => K r x y * F x) = mean F := by
  simp_rw [mean_mul_right, mean_K, one_mul]

/-- Section 4, auxiliary to (8). The second marginal is also uniform. This removes
the kernel after the pointwise Jensen estimate in `noise_contract`. -/
lemma K_right (r : ℝ) (F : Point n → ℝ) :
    mean (fun x => mean fun y => K r x y * F y) = mean F := by
  rw [mean_comm]
  simp_rw [mean_mul_right, mean_K', one_mul]

/-- Section 2, (5) (`gen`). The mixed moment of two functions under the kernel is
the generating polynomial of their products of Fourier coefficients, evaluated at `r`. -/
lemma K_bilin (r : ℝ) (f g : Point n → ℝ) :
    mean (fun x => mean fun y => K r x y * (f x * g y)) =
      ∑ S : Finset (Fin n), r ^ S.card * coeff f S * coeff g S := by
  unfold K
  simp_rw [sum_mul, mean_sum]
  apply sum_congr rfl
  intro S _
  have h : ∀ x y, r ^ S.card * (walsh S x * walsh S y) * (f x * g y) =
      (r ^ S.card * (f x * walsh S x)) * (g y * walsh S y) := by
    intros; ring
  simp_rw [h, mean_mul_left, mean_mul_right, mean_mul_left]
  rfl

/-- Section 4, identity before (8) (`near`). The bilinear form of `I - T_r` is half
the mean product of the two differences. Taking `g = f` gives the quadratic form. -/
lemma K_dirichlet (r : ℝ) (f g : Point n → ℝ) :
    ∑ S : Finset (Fin n), (1 - r ^ S.card) * (coeff f S * coeff g S) =
      (1 / 2) * mean (fun x => mean fun y => K r x y * ((f x - f y) * (g x - g y))) := by
  -- Separate the two diagonal terms from the two mixed moments.
  have expandDifferences : ∀ x y, K r x y * ((f x - f y) * (g x - g y)) =
      K r x y * (f x * g x) + K r x y * (f y * g y) - K r x y * (f x * g y)
        - K r x y * (g x * f y) := by
    intros; ring
  simp_rw [expandDifferences, mean_sub, mean_add]
  rw [K_left r (fun x => f x * g x), K_right r (fun y => f y * g y), K_bilin, K_bilin, parseval]
  have swapFactors : ∑ S : Finset (Fin n), r ^ S.card * coeff g S * coeff f S =
      ∑ S : Finset (Fin n), r ^ S.card * coeff f S * coeff g S :=
    sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  have subtractNoise : ∑ S : Finset (Fin n), (1 - r ^ S.card) * (coeff f S * coeff g S) =
      ∑ S : Finset (Fin n), coeff f S * coeff g S -
        ∑ S : Finset (Fin n), r ^ S.card * coeff f S * coeff g S := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (by intros; ring)
  rw [swapFactors, subtractNoise]
  ring

/-- Section 1, definition preceding Theorem 1. The real noise operator `T_r` in
kernel form, with its spectral pairing proved in `noise_pair`. -/
def noise (r : ℝ) (f : Point n → ℝ) (x : Point n) : ℝ := mean fun y => K r x y * f y

/-- Section 2, (5) (`gen`). Pair `T_r f` with `g` in the uniform mean. In particular
`r = 1 - δ` gives the mass at zero after thinning when `g` is the test function. -/
lemma noise_pair (r : ℝ) (f g : Point n → ℝ) :
    mean (fun x => noise r f x * g x) =
      ∑ S : Finset (Fin n), r ^ S.card * coeff f S * coeff g S := by
  have h : ∀ x, noise r f x * g x = mean (fun y => K r x y * (g x * f y)) := by
    intro x
    unfold noise
    rw [← mean_mul_right]
    congr 1
    funext y
    ring
  simp_rw [h]
  rw [K_bilin]
  exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

/-! ### Jensen and Hölder for means -/

/-- Section 4, auxiliary to the proof of (3). Convert a density relative to `mean`
into the individual weights required by the finite Jensen inequality. -/
lemma mean_eq_wsum (w F : Point n → ℝ) :
    mean (fun y => w y * F y) = ∑ y, (w y / Fintype.card (Point n)) * F y := by
  unfold mean
  rw [sum_div]
  exact sum_congr rfl (fun _ _ => (div_mul_eq_mul_div₀ _ _ _).symm)

/-- Section 4, auxiliary to (3). Jensen for the power `a ≥ 1` under a normalized
nonnegative density, later applied to a row of `K r`. -/
lemma wmean_rpow_le {w z : Point n → ℝ} (hw : ∀ y, 0 ≤ w y) (hw1 : mean w = 1)
    (hz : ∀ y, 0 ≤ z y) {a : ℝ} (ha : 1 ≤ a) :
    mean (fun y => w y * z y) ^ a ≤ mean (fun y => w y * z y ^ a) := by
  rw [mean_eq_wsum, mean_eq_wsum]
  refine (convexOn_rpow ha).map_sum_le (t := univ) (w := fun y => w y / Fintype.card (Point n))
    (p := z) ?_ ?_ ?_
  · intro y _
    exact div_nonneg (hw y) card_point_pos.le
  · rw [← sum_div]
    exact hw1
  · intro y _
    exact hz y

/-- Section 2, Lemma 2 (`erasure`). Jensen under the uniform mean compares moments
on a restricted cube, in particular the second moment with the `p`th moment. -/
lemma mean_rpow_le {z : Point n → ℝ} (hz : ∀ y, 0 ≤ z y) {a : ℝ} (ha : 1 ≤ a) :
    mean z ^ a ≤ mean (fun y => z y ^ a) := by
  have h := wmean_rpow_le (w := fun _ : Point n => 1) (z := z) (fun _ => zero_le_one)
    (mean_const 1) hz ha
  simpa using h

/-- Section 5, Theorem 1, second inequality in (2) (`heat`). Hölder for the uniform
mean, with both cardinality factors absorbed using the conjugate exponents. -/
lemma mean_holder {a b : Point n → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) {P Q : ℝ}
    (hPQ : P.HolderConjugate Q) :
    mean (fun y => a y * b y) ≤
      mean (fun y => a y ^ P) ^ (1 / P) * mean (fun y => b y ^ Q) ^ (1 / Q) := by
  have hN := card_point_pos (n := n)
  have holderSum := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (Point n)) hPQ
    (fun y _ => ha y) (fun y _ => hb y)
  have hA : 0 ≤ ∑ y, a y ^ P := sum_nonneg fun y _ => Real.rpow_nonneg (ha y) P
  have hB : 0 ≤ ∑ y, b y ^ Q := sum_nonneg fun y _ => Real.rpow_nonneg (hb y) Q
  have reciprocalSum : 1 / P + 1 / Q = 1 := by simpa [one_div] using hPQ.inv_add_inv_eq_one
  unfold mean
  rw [Real.div_rpow hA hN.le, Real.div_rpow hB hN.le, div_mul_div_comm,
    ← Real.rpow_add hN, reciprocalSum, Real.rpow_one]
  exact div_le_div_of_nonneg_right holderSum hN.le

/-! ### Contraction of the noise operator -/

/-- Section 4, proof of (3) (`energy`). `T_r` contracts the `p`th absolute moment
by conditional Jensen and the uniform second marginal. -/
lemma noise_contract {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {p : ℝ} (hp : 1 ≤ p)
    (f : Point n → ℝ) : moment p (noise r f) ≤ moment p f := by
  unfold moment
  have rowBound : ∀ x, |noise r f x| ^ p ≤ mean (fun y => K r x y * |f y| ^ p) := by
    intro x
    have ha : |noise r f x| ≤ mean (fun y => K r x y * |f y|) := by
      unfold noise
      refine (abs_mean_le _).trans (le_of_eq ?_)
      congr 1
      funext y
      rw [abs_mul, abs_of_nonneg (K_nonneg h0 h1 x y)]
    refine (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)).trans ?_
    exact wmean_rpow_le (fun y => K_nonneg h0 h1 x y) (mean_K r x) (fun y => abs_nonneg _) hp
  refine (mean_le_mean rowBound).trans (le_of_eq ?_)
  exact K_right r (fun y => |f y| ^ p)

end
end HeatCube
