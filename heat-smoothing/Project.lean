import Noise
import TwoPoint
import Mathlib.Analysis.MeanInequalities

/-!
# Noise and the low-degree projection

Section 4 of `heat.tex` compares the pairing against Φ(f) with the pairing
against the low-degree test. The first step, `noise_gap`, is the Fourier
form of (8) (`near`). For the proof of (3) (`energy`), `low_dist` controls
the discarded mass of H and `proj_bound` controls the change of test.

The paper uses Hölder followed by a norm estimate. Here we apply weighted
AM–GM pointwise with weights `1/p`, `1/2` and `(s-1)/2`, where `s` is the
paper's `b = 2 - 2/p`. Normalizing the error by 16 gives the bound `1/4`
directly, including the endpoint `s = 1`.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 1, (3) (`energy`). Nonnegativity of the spectral energy also
handles the zero-moment case when removing the normalization in Section 5. -/
lemma energy_nonneg (h : Point n → ℝ) : 0 ≤ energy h :=
  sum_nonneg fun S _ => by positivity

/-- Section 4, last step of (8) (`near`). Bernoulli's inequality bounds the
loss on level `j` by `u * j`, so the full loss is at most `u * energy H`. -/
private lemma noise_loss_le_energy (H : Point n → ℝ) {u : ℝ} (hu1 : u ≤ 1) :
    ∑ S : Finset (Fin n), (1 - (1 - u) ^ S.card) * (coeff H S * coeff H S) ≤
      u * energy H := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  have hb := one_add_mul_le_pow (a := -u) (by linarith) S.card
  rw [← sub_eq_add_neg] at hb
  have hlevel : 1 - (1 - u) ^ S.card ≤ S.card * u := by linarith
  calc
    (1 - (1 - u) ^ S.card) * (coeff H S * coeff H S) ≤ S.card * u * (coeff H S * coeff H S) :=
      mul_le_mul_of_nonneg_right hlevel (mul_self_nonneg _)
    _ = _ := by ring

/-- Section 4, (8) (`near`) before normalizing the moment. The upper half
of (7) (`twopoint`) compares the two Dirichlet forms for the noise kernel. -/
lemma noise_gap {p : ℝ} (hp : 2 ≤ p) (f : Point n → ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ S : Finset (Fin n), (1 - (1 - u) ^ S.card) *
        (coeff f S * coeff (fun x => signedPower (p - 1) (f x)) S)
      ≤ 2 * u * energy (fun x => signedPower (p / 2) (f x)) := by
  let H := fun x => signedPower (p / 2) (f x)
  have hlevels := noise_loss_le_energy H hu1
  rw [K_dirichlet] at hlevels ⊢
  have hedge : mean (fun x => mean fun y => K (1 - u) x y * ((f x - f y) *
        (signedPower (p - 1) (f x) - signedPower (p - 1) (f y)))) ≤
      mean (fun x => mean fun y => 2 * (K (1 - u) x y *
        ((H x - H y) * (H x - H y)))) := by
    apply mean_le_mean
    intro x
    apply mean_le_mean
    intro y
    have hK := K_nonneg (r := 1 - u) (by linarith) (by linarith) x y
    have h := mul_le_mul_of_nonneg_left (twopoint_upper hp (f x) (f y)) hK
    unfold H
    nlinarith only [h]
  simp_rw [mean_mul_left] at hedge
  change _ ≤ 2 * u * energy H
  linarith only [hedge, hlevels]

/-- Section 4, proof of (3) (`energy`). The test polynomial `g` is the
orthogonal Walsh projection of `H` through level `k`, without rescaling. -/
def low (k : ℕ) (H : Point n → ℝ) (x : Point n) : ℝ :=
  ∑ S : Finset (Fin n), (if S.card ≤ k then coeff H S else 0) * walsh S x

/-- Section 4, proof of (3). The projection keeps exactly the coefficients
of order at most `k`, giving the degree hypothesis of (6) (`decay`). -/
lemma coeff_low (k : ℕ) (H : Point n → ℝ) (S : Finset (Fin n)) :
    coeff (low k H) S = if S.card ≤ k then coeff H S else 0 :=
  coeff_poly _ S

/-- Section 4, proof of (3). Parseval gives the squared norm bound on the
projection needed for both the thinning estimate and the change of test. -/
lemma low_sq (k : ℕ) (H : Point n → ℝ) :
    mean (fun x => low k H x ^ 2) ≤ mean (fun x => H x ^ 2) := by
  have h1 := parseval (low k H) (low k H)
  have h2 := parseval H H
  simp only [← sq] at h1 h2
  rw [h1, h2]
  apply sum_le_sum
  intro S _
  rw [coeff_low]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Section 4, proof of (3). Every discarded level has weight at least
`k+1` in the energy, which bounds the squared error by `energy H / (k+1)`. -/
lemma low_dist (k : ℕ) (H : Point n → ℝ) :
    mean (fun x => (H x - low k H x) ^ 2) ≤ energy H / ((k : ℝ) + 1) := by
  have h1 := parseval (fun x => H x - low k H x) (fun x => H x - low k H x)
  simp only [← sq] at h1
  rw [h1]
  unfold energy
  rw [sum_div]
  apply sum_le_sum
  intro S _
  rw [coeff_sub, coeff_low]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  split_ifs with h
  · rw [sub_self, zero_pow two_ne_zero]
    positivity
  · rw [sub_zero, le_div_iff₀ hk]
    have : (k : ℝ) + 1 ≤ S.card := by exact_mod_cast not_le.mp h
    nlinarith [sq_nonneg (coeff H S)]

/-- Section 4, auxiliary for the Hölder step in the proof of (3).
The range of `s` controls the signed-power estimate and the identity gives
the sum of the three weights used below. -/
private lemma projection_exponents {p s : ℝ} (hp : 2 ≤ p) (hs : s = 2 - 2 / p) :
    1 ≤ s ∧ s ≤ 2 ∧ 1 / p + 1 / 2 + (s - 1) / 2 = 1 := by
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p ≤ 1 := (div_le_one hp0).mpr hp
  have hpos : 0 < 2 / p := by positivity
  rw [hs]
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp
  ring

/-- Section 4, auxiliary for the proof of (3). Weighted AM–GM applied to
`A^p`, `B²` and `D²` is the pointwise form of the three-factor Hölder step. -/
private lemma projection_young {p s : ℝ} (hp : 0 < p) (hs : 1 ≤ s)
    (hw : 1 / p + 1 / 2 + (s - 1) / 2 = 1) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    A * B * D ^ (s - 1) ≤ 1 / p * A ^ p + 1 / 2 * B ^ 2 + (s - 1) / 2 * D ^ 2 := by
  have am := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / p) (w₂ := 1 / 2)
    (w₃ := (s - 1) / 2) (p₁ := A ^ p) (p₂ := B ^ 2) (p₃ := D ^ 2)
    (by positivity) (by norm_num) (by linarith) (Real.rpow_nonneg hA p) (sq_nonneg _)
    (sq_nonneg _) hw
  have eA : (A ^ p) ^ (1 / p) = A := by
    rw [← Real.rpow_mul hA, mul_one_div_cancel hp.ne', Real.rpow_one]
  have eB : (B ^ 2) ^ ((1 : ℝ) / 2) = B := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hB]
  have eD : (D ^ 2) ^ ((s - 1) / 2) = D ^ (s - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD]
    congr 1
    push_cast
    ring
  rwa [eA, eB, eD] at am

/-- Section 4, auxiliary for the projection error in the proof of (3).
Use `16 * B` for the normalized difference and `D / 2` for the normalized
sum of magnitudes. The factor `1/4` covers the Lipschitz constant 2. -/
lemma mix3 {p s : ℝ} (hp : 2 ≤ p) (hs : s = 2 - 2 / p) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) :
    A * (2 * B * D ^ (s - 1)) ≤
      (1 / 4) * (1 / p * A ^ p + 1 / 2 * (16 * B) ^ 2 + (s - 1) / 2 * (D / 2) ^ 2) := by
  obtain ⟨hs1, hs2, hw⟩ := projection_exponents hp hs
  have htwo : (2 : ℝ) ^ (s - 1) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show s - 1 ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hscale : D ^ (s - 1) ≤ 2 * (D / 2) ^ (s - 1) := by
    calc
      D ^ (s - 1) = (2 * (D / 2)) ^ (s - 1) := by rw [show 2 * (D / 2) = D by ring]
      _ = 2 ^ (s - 1) * (D / 2) ^ (s - 1) := by
        rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) (show 0 ≤ D / 2 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by positivity) _)
  calc
    A * (2 * B * D ^ (s - 1)) ≤ A * (2 * B * (2 * (D / 2) ^ (s - 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity)) hA
    _ = (1 / 4) * (A * (16 * B) * (D / 2) ^ (s - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (projection_young (B := 16 * B) (D := D / 2) (by linarith) hs1 hw hA
        (by positivity) (by positivity)) (by norm_num)

/-- Section 4, proof of (3). Apply the signed-power difference bound to
`v,w` and bound its product with the value `a` of the noisy function. -/
private lemma projection_pointwise {p s : ℝ} (hp : 2 ≤ p) (hs : s = 2 - 2 / p)
    (a v w : ℝ) :
    a * (signedPower s v - signedPower s w) ≤
      (1 / 4) * (1 / p * |a| ^ p + 1 / 2 * (16 * |v - w|) ^ 2 +
        (s - 1) / 2 * ((|v| + |w|) / 2) ^ 2) := by
  obtain ⟨hs1, hs2, _⟩ := projection_exponents hp hs
  calc
    a * (signedPower s v - signedPower s w) ≤ |a| * |signedPower s v - signedPower s w| := by
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ |a| * (2 * |v - w| * (|v| + |w|) ^ (s - 1)) :=
      mul_le_mul_of_nonneg_left (signedPower_lip hs1 hs2 v w) (abs_nonneg _)
    _ ≤ _ := mix3 hp hs (abs_nonneg _) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Section 4, proof of (3). If the squared error is at most `1/256`,
replacing `M_s(H)` by `M_s(g)` in the noisy pairing costs at most `1/4`
in the direction needed to combine (8) (`near`) with (6) (`decay`). -/
lemma proj_bound {p s : ℝ} (hp : 2 ≤ p) (hs : s = 2 - 2 / p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (f H g : Point n → ℝ) (hf : moment p f ≤ 1)
    (hH : mean (fun x => H x ^ 2) ≤ 1) (hg : mean (fun x => g x ^ 2) ≤ 1)
    (hd : mean (fun x => (H x - g x) ^ 2) ≤ 1 / 256) :
    mean (fun x => noise r f x * (signedPower s (H x) - signedPower s (g x))) ≤ 1 / 4 := by
  obtain ⟨hs1, _, hw⟩ := projection_exponents hp hs
  have hp0 : 0 < p := by linarith
  refine (mean_le_mean fun x => projection_pointwise hp hs (noise r f x) (H x) (g x)).trans ?_
  simp only [mean_mul_left, mean_add]
  have m1 : mean (fun x => |noise r f x| ^ p) ≤ 1 :=
    (noise_contract hr0 hr1 (by linarith) f).trans hf
  have m2 : mean (fun x => (16 * |H x - g x|) ^ 2) ≤ 1 := by
    have e : (fun x => (16 * |H x - g x|) ^ 2) = fun x => 256 * (H x - g x) ^ 2 := by
      funext x
      rw [mul_pow, sq_abs]
      norm_num
    rw [e, mean_mul_left]
    linarith
  have m3 : mean (fun x => ((|H x| + |g x|) / 2) ^ 2) ≤ 1 := by
    have hle : ∀ x, ((|H x| + |g x|) / 2) ^ 2 ≤ (1 / 2) * H x ^ 2 + (1 / 2) * g x ^ 2 := by
      intro x
      nlinarith [sq_nonneg (|H x| - |g x|), sq_abs (H x), sq_abs (g x)]
    refine (mean_le_mean hle).trans ?_
    rw [mean_add, mean_mul_left, mean_mul_left]
    linarith
  have hp' : 0 ≤ 1 / p := by positivity
  have hs' : 0 ≤ (s - 1) / 2 := by linarith
  linarith only [hw, m2, mul_le_mul_of_nonneg_left m1 hp', mul_le_mul_of_nonneg_left m3 hs']

end
end HeatCube
