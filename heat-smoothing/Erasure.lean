import Restrict
import Weights
import Bonami
import Noise
import TwoPoint
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variation of the signed level masses under random erasures

Section 2, Lemma 2 (`erasure`). The paper calls the power of the test polynomial
`b`, written `s` here. For a fixed retained set `T`, `level_le` groups coefficients
by their intersections with `T`, and `perT` bounds their variation by two moments.

As noted in Section 8, Lean uses Young's inequality before averaging in the frozen
coordinates and in `T`. This yields `(1 + 2 * δ) ^ k` instead of the paper's
`(1 + 2 * δ) ^ (k / q)`. Both give the exponential bound used in Section 3.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 2, Lemma 2 (`erasure`). Convert a square raised to half an
exponent to the absolute power used in the moment of the input. -/
lemma sq_rpow_half (v a : ℝ) : (v ^ 2) ^ (a / 2) = |v| ^ a := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg v)]
  congr 1
  push_cast
  ring

/-- Section 2, Lemma 2 (`erasure`). The mass at level `l` for one fixed mask
is a sum of the signed masses with prescribed intersection `U` of size `l`. -/
private lemma level_mass_eq (T : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) (l : ℕ) :
    (∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0) =
      ∑ U : Finset (Fin n), if U.card = l then
        (∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0) else 0 := by
  have h : ∀ U : Finset (Fin n), (if U.card = l then
      (∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0) else 0) =
      ∑ S : Finset (Fin n), if U.card = l then (if S ∩ T = U then μ S else 0) else 0 := by
    intro U
    by_cases h : U.card = l <;> simp [h]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (S ∩ T)]
  · simp
  · intro U _ hU
    simp [Ne.symm hU]
  · simp

/-- Section 2, Lemma 2 (`erasure`). Coarsening from intersections to their
cardinalities cannot increase the sum of absolute masses. -/
lemma level_le (T : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    ∑ l ∈ range (n + 1), |∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0| ≤
      ∑ U : Finset (Fin n), |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0| := by
  calc ∑ l ∈ range (n + 1), |∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0|
      ≤ ∑ l ∈ range (n + 1), ∑ U : Finset (Fin n), if U.card = l then
          |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0| else 0 := by
        apply sum_le_sum
        intro l _
        rw [level_mass_eq T μ l]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun U _ => ?_))
        split_ifs <;> simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro U _
        simp [card_lt U]

/-- Section 2, Lemma 2 (`erasure`). The identity `s * q = 2` turns the
`q`th power of the squared test value into the fourth power of `g`. -/
lemma signedPower_sq_rpow {s q : ℝ} (hsq : s * q = 2) (v : ℝ) :
    (signedPower s v ^ 2) ^ q = v ^ 4 := by
  have h1 : signedPower s v ^ 2 = |v| ^ (2 * s) := by
    have := signedPower_sq (2 * s) v
    rwa [show 2 * s / 2 = s by ring] at this
  rw [h1, ← Real.rpow_mul (abs_nonneg v),
    show 2 * s * q = ((4 : ℕ) : ℝ) by rw [mul_assoc, hsq]; norm_num,
    Real.rpow_natCast, ← abs_pow, abs_of_nonneg (by positivity)]

/-- Section 2, Lemma 2 (`erasure`). Rewrite the powers of the conditional
second norms appearing on the two sides of Young's inequality. -/
private lemma sqrt_rpow_half {v : ℝ} (hv : 0 ≤ v) (a : ℝ) :
    (√v) ^ a = v ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv]
  congr 1
  ring

/-- Section 2, Lemma 2 (`erasure`). Jensen gives the comparison of the
conditional second norm with the `p`th norm of the restricted input. -/
private lemma input_norm_le {p : ℝ} (hp : 2 ≤ p) (v : Point n → ℝ) :
    (√(mean (fun y => v y ^ 2))) ^ p ≤ mean (fun y => |v y| ^ p) := by
  have hv : 0 ≤ mean (fun y => v y ^ 2) := mean_nonneg fun y => sq_nonneg _
  rw [sqrt_rpow_half hv]
  have h := mean_rpow_le (z := fun y => v y ^ 2) (fun y => sq_nonneg _)
    (a := p / 2) (by linarith)
  simp_rw [sq_rpow_half] at h
  exact h

/-- Section 2, Lemma 2 (`erasure`). For the signed-power test, combine
Jensen with (4) (`bonami`) on the resampled signs. The resulting squared
coefficient sum will be averaged over the frozen signs in `perT`. -/
private lemma test_norm_le {s q : ℝ} (hq1 : 1 ≤ q) (hsq : s * q = 2)
    (T : Finset (Fin n)) (g : Point n → ℝ) (x : Point n) :
    (√(mean (fun y => signedPower s (g (mix T x y)) ^ 2))) ^ q ≤
      ∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * rc T g U x ^ 2 := by
  have hY : 0 ≤ mean (fun y => signedPower s (g (mix T x y)) ^ 2) :=
    mean_nonneg fun y => sq_nonneg _
  have hB : 0 ≤ ∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * rc T g U x ^ 2 :=
    sum_nonneg fun U _ => by positivity
  rw [sqrt_rpow_half hY]
  have j := mean_rpow_le (z := fun y => signedPower s (g (mix T x y)) ^ 2)
    (fun y => sq_nonneg _) (a := q) hq1
  simp_rw [signedPower_sq_rpow hsq] at j
  have bon := bonami (fun y => g (mix T x y))
  have h2 : (mean (fun y => signedPower s (g (mix T x y)) ^ 2) ^ (q / 2)) ^ 2 ≤
      (∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * rc T g U x ^ 2) ^ 2 := by
    rw [rpow_half_sq hY]
    exact j.trans bon
  exact (abs_le_of_sq_le_sq' h2 hB).2

/-- Section 2, Lemma 2 (`erasure`). For fixed `T` and frozen values `x`,
Cauchy–Schwarz and Parseval reduce the sum of absolute coefficient products
to two second norms. Young's inequality separates their contributions. -/
lemma pointwise_bound {p q s : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hsq : s * q = 2)
    (T : Finset (Fin n)) (f g : Point n → ℝ) (x : Point n) :
    ∑ U : Finset (Fin n), |rc T f U x * rc T (fun z => signedPower s (g z)) U x| ≤
      mean (fun y => |f (mix T x y)| ^ p) / p +
        (∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * rc T g U x ^ 2) / q := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Finset (Fin n)))
    (fun U => |rc T f U x|) (fun U => |rc T (fun z => signedPower s (g z)) U x|)
  simp_rw [sq_abs, rc_parseval] at cs
  simp_rw [abs_mul]
  refine cs.trans ?_
  refine (Real.young_inequality_of_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hpq).trans ?_
  exact add_le_add
    (div_le_div_of_nonneg_right (input_norm_le hp (fun y => f (mix T x y))) hpq.pos.le)
    (div_le_div_of_nonneg_right (test_norm_le hpq.symm.lt.le hsq T g x) hpq.symm.pos.le)

/-- Section 2, Lemma 2 (`erasure`). Average the right side of (4) over the
frozen signs. For each original coefficient the weight depends only on
the size of its intersection with `T`. -/
private lemma restricted_weight_mean (T : Finset (Fin n)) (g : Point n → ℝ) :
    ∑ U : Finset (Fin n), mean (fun x => (3 : ℝ) ^ U.card * rc T g U x ^ 2) =
      ∑ S : Finset (Fin n), (3 : ℝ) ^ (S ∩ T).card * coeff g S ^ 2 := by
  have h1 : ∀ U : Finset (Fin n), mean (fun x => (3 : ℝ) ^ U.card * rc T g U x ^ 2) =
      ∑ S : Finset (Fin n), if S ∩ T = U then (3 : ℝ) ^ (S ∩ T).card * coeff g S ^ 2
        else 0 := by
    intro U
    rw [mean_mul_left]
    simp_rw [sq, rc_pair, mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases h : S ∩ T = U <;> simp [h]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp

/-- Section 2, Lemma 2 (`erasure`). Bound the variation for one retained
set after averaging in `x`. The two terms carry the Young weights `1/p`
and `1/q` explained in Section 8. -/
lemma perT {p q s : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hsq : s * q = 2)
    (T : Finset (Fin n)) (f g : Point n → ℝ) :
    ∑ U : Finset (Fin n),
      |mean (fun x => rc T f U x * rc T (fun z => signedPower s (g z)) U x)| ≤
      moment p f / p + (∑ S : Finset (Fin n), (3 : ℝ) ^ (S ∩ T).card * coeff g S ^ 2) / q := by
  calc ∑ U : Finset (Fin n),
        |mean (fun x => rc T f U x * rc T (fun z => signedPower s (g z)) U x)|
      ≤ ∑ U : Finset (Fin n),
        mean (fun x => |rc T f U x * rc T (fun z => signedPower s (g z)) U x|) :=
        sum_le_sum fun U _ => abs_mean_le _
    _ = mean (fun x => ∑ U : Finset (Fin n),
          |rc T f U x * rc T (fun z => signedPower s (g z)) U x|) := (mean_sum _ _).symm
    _ ≤ mean (fun x => mean (fun y => |f (mix T x y)| ^ p) / p +
          (∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * rc T g U x ^ 2) / q) :=
        mean_le_mean fun x => pointwise_bound hp hpq hsq T f g x
    _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [mean_add, mean_mul_right, mean_mul_right, mean_mix T (fun z => |f z| ^ p), mean_sum]
        simp only [restricted_weight_mean, moment]

/-- Section 2, Lemma 2 (`erasure`). Take absolute values before averaging
in `T`, then replace the variation over levels by that over intersections. -/
private lemma variation_le_mask_average {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (μ : Finset (Fin n) → ℝ) :
    ∑ l ∈ range (n + 1), |nuδ μ δ l| ≤
      ∑ T : Finset (Fin n), wδ δ T *
        ∑ U : Finset (Fin n), |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0| := by
  calc ∑ l ∈ range (n + 1), |nuδ μ δ l|
      ≤ ∑ l ∈ range (n + 1), ∑ T : Finset (Fin n), wδ δ T *
          |∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0| := by
        apply sum_le_sum
        intro l _
        unfold nuδ
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun T _ => ?_))
        rw [abs_mul, abs_of_nonneg (wδ_nonneg h0 h1 T)]
    _ = ∑ T : Finset (Fin n), wδ δ T * ∑ l ∈ range (n + 1),
          |∑ S : Finset (Fin n), if (S ∩ T).card = l then μ S else 0| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ _ := sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (level_le T μ) (wδ_nonneg h0 h1 T)

/-- Section 2, Lemma 2 (`erasure`). Average the two terms in `perT`.
Each selected coordinate in `S` contributes a factor of three, so the
expected weight at `S` is `(1 + 2 * δ) ^ S.card`. -/
private lemma mask_average_eq (δ p q : ℝ) (f g : Point n → ℝ) :
    ∑ T : Finset (Fin n), wδ δ T * (moment p f / p +
        (∑ S : Finset (Fin n), (3 : ℝ) ^ (S ∩ T).card * coeff g S ^ 2) / q) =
      moment p f / p + (∑ S : Finset (Fin n), (1 + 2 * δ) ^ S.card * coeff g S ^ 2) / q := by
  simp_rw [mul_add, sum_add_distrib]
  rw [← sum_mul, sum_w, one_mul]
  congr 1
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp_rw [← mul_assoc]
  rw [← sum_mul, sum_w_pow]
  congr 2
  ring

/-- Section 2, Lemma 2 (`erasure`). Apply the degree cutoff after averaging,
then use Parseval and the unit second moment bound on `g`. -/
private lemma spectral_weight_le {δ : ℝ} (h0 : 0 ≤ δ) (g : Point n → ℝ) (k : ℕ)
    (hg : mean (fun x => g x ^ 2) ≤ 1)
    (hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0) :
    ∑ S : Finset (Fin n), (1 + 2 * δ) ^ S.card * coeff g S ^ 2 ≤ (1 + 2 * δ) ^ k := by
  have hpar := parseval g g
  simp only [← sq] at hpar
  calc ∑ S : Finset (Fin n), (1 + 2 * δ) ^ S.card * coeff g S ^ 2
      ≤ ∑ S : Finset (Fin n), (1 + 2 * δ) ^ k * coeff g S ^ 2 := by
        apply sum_le_sum
        intro S _
        rcases le_or_gt S.card k with hS | hS
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) hS) (sq_nonneg _)
        · simp [hk S hS]
    _ = (1 + 2 * δ) ^ k * mean (fun x => g x ^ 2) := by rw [hpar, mul_sum]
    _ ≤ (1 + 2 * δ) ^ k := mul_le_of_le_one_right (by positivity) hg

/-- Section 2, Lemma 2 (`erasure`), Young variant in Section 8.
The two unit moment hypotheses give total variation at most `(1 + 2 * δ) ^ k`.
No tail assumption on `f` enters until Section 3. -/
theorem erasure {p q s : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hsq : s * q = 2)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f g : Point n → ℝ) (k : ℕ)
    (hf : moment p f ≤ 1) (hg : mean (fun x => g x ^ 2) ≤ 1)
    (hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0) :
    ∑ l ∈ range (n + 1),
      |nuδ (fun S => coeff f S * coeff (fun z => signedPower s (g z)) S) δ l| ≤
      (1 + 2 * δ) ^ k := by
  let μ := fun S => coeff f S * coeff (fun z => signedPower s (g z)) S
  have hY : (1 : ℝ) ≤ (1 + 2 * δ) ^ k := one_le_pow₀ (by linarith)
  have hG := spectral_weight_le h0 g k hg hk
  refine (variation_le_mask_average h0 h1 μ).trans ?_
  calc ∑ T : Finset (Fin n), wδ δ T *
          ∑ U : Finset (Fin n), |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0|
      ≤ ∑ T : Finset (Fin n), wδ δ T * (moment p f / p +
          (∑ S : Finset (Fin n), (3 : ℝ) ^ (S ∩ T).card * coeff g S ^ 2) / q) := by
        apply sum_le_sum
        intro T _
        apply mul_le_mul_of_nonneg_left _ (wδ_nonneg h0 h1 T)
        unfold μ
        simp_rw [← rc_pair]
        exact perT hp hpq hsq T f g
    _ = moment p f / p + (∑ S : Finset (Fin n), (1 + 2 * δ) ^ S.card * coeff g S ^ 2) / q :=
        mask_average_eq δ p q f g
    _ ≤ (1 + 2 * δ) ^ k / p + (1 + 2 * δ) ^ k / q :=
        add_le_add (div_le_div_of_nonneg_right (hf.trans hY) hpq.pos.le)
          (div_le_div_of_nonneg_right hG hpq.symm.pos.le)
    _ = (1 + 2 * δ) ^ k := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hpq.inv_add_inv_eq_one, mul_one]

end
end HeatCube
