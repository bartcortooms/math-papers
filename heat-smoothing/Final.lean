import Link
import Project

/-!
# The scalar energy estimate

This file finishes the thinning proof in Section 4 of `heat.tex`. The three
bounds in `energy_parameters` control the loss in (8) (`near`), the squared
projection error, and the exponent in (6) (`decay`). Expressing all three
pairings as means lets `energy_normalized` make the comparison directly.

As recorded in Section 8, Lean proves (3) (`energy`) with a non-strict
inequality. The final theorem `energyBound` removes the normalization by
homogeneity, as used in Section 5 to prove Theorem 1.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 4, proof of (3) (`energy`). Choose the largest `J` with
`2^J (J+1) ≤ d`. Maximality gives the upper bound on `d`, and the last
inequality gives `J+1 ≤ L(d)`. -/
lemma params (d : ℕ) (hd : 1 ≤ d) :
    ∃ J : ℕ, 2 ^ J * (J + 1) ≤ d ∧ d < 4 * 2 ^ J * (J + 1) ∧ J ≤ Nat.log 2 d := by
  have hJ : 2 ^ (Nat.findGreatest (fun J => 2 ^ J * (J + 1) ≤ d) d) *
      (Nat.findGreatest (fun J => 2 ^ J * (J + 1) ≤ d) d + 1) ≤ d :=
    Nat.findGreatest_spec (P := fun J => 2 ^ J * (J + 1) ≤ d) (Nat.zero_le d) (by simpa using hd)
  generalize hJdef : Nat.findGreatest (fun J => 2 ^ J * (J + 1) ≤ d) d = J at hJ
  have hJ2 : d < 2 ^ (J + 1) * (J + 2) := by
    by_cases h : J + 1 ≤ d
    · have h' := Nat.findGreatest_is_greatest (P := fun J => 2 ^ J * (J + 1) ≤ d)
        (k := J + 1) (by rw [hJdef]; exact Nat.lt_succ_self J) h
      exact not_le.mp h'
    · have h1 : 1 ≤ 2 ^ (J + 1) := Nat.one_le_two_pow
      nlinarith
  have h2 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  refine ⟨J, hJ, ?_, ?_⟩
  · have : 2 ^ (J + 1) * (J + 2) ≤ 4 * 2 ^ J * (J + 1) := by
      rw [pow_succ]
      nlinarith [Nat.zero_le (2 ^ J * J)]
    omega
  · exact Nat.le_log_of_pow_le (by norm_num)
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos J)) hJ)

/-- Section 4, final contradiction in the proof of (3). The rational
upper bound `2/3` for the contribution of (6) leaves room for both errors. -/
lemma exp_neg_half : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
  have h := Real.add_one_le_exp ((1 : ℝ) / 2)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Section 4, arithmetic in the proof of (3). With `t = 2^J`, `m = J+1`
and `kR` the real value of the cutoff, bound `2uE`, `E/(k+1)` and the
exponent of (6), respectively. -/
lemma arith {E t m dR kR : ℝ} (hm : 1 ≤ m) (ht : 0 < t) (hk0 : 0 ≤ kR)
    (ha : t * m ≤ dR) (hb : dR < 4 * t * m) (hE : E < dR / (1024 * m ^ 2))
    (hk1 : kR ≤ dR / (4 * m ^ 2)) (hk2 : dR < (kR + 1) * (4 * m ^ 2)) :
    2 * (1 / t) * E < 1 / 128 ∧ E / (kR + 1) ≤ 1 / 256 ∧
      (2 * kR * m - dR / m) / t ≤ -(1 / 2) := by
  have hm0 : 0 < m := by linarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hE1 : E * (1024 * m ^ 2) < dR := (lt_div_iff₀ (by positivity)).mp hE
  refine ⟨?_, ?_, ?_⟩
  · have h1 : E * (1024 * m ^ 2) < (t / 256) * (1024 * m ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hm2 ht.le]
    have h2 : E < t / 256 := lt_of_mul_lt_mul_right h1 (by positivity)
    rw [show 2 * (1 / t) * E = (2 * E) / t by ring, div_lt_iff₀ ht]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ ht]
    have hw : t ≤ dR / m := (le_div_iff₀ hm0).mpr ha
    have hkm : kR * m ≤ (dR / m) / 4 := by
      calc kR * m ≤ dR / (4 * m ^ 2) * m := mul_le_mul_of_nonneg_right hk1 hm0.le
        _ = (dR / m) / 4 := by field_simp
    linarith

/-- Section 4, auxiliary for (3). Natural division gives the projection
cutoff `k = ⌊d/(4m²)⌋`. Both sides of the floor estimate are needed. -/
private lemma projection_cut (d J : ℕ) :
    ∃ k : ℕ, (k : ℝ) ≤ d / (4 * ((J : ℝ) + 1) ^ 2) ∧
      (d : ℝ) < ((k : ℝ) + 1) * (4 * ((J : ℝ) + 1) ^ 2) := by
  refine ⟨d / (4 * (J + 1) ^ 2), ?_, ?_⟩
  · have h := Nat.cast_div_le (α := ℝ) (m := d) (n := 4 * (J + 1) ^ 2)
    push_cast at h
    exact h
  · have h : d < (d / (4 * (J + 1) ^ 2) + 1) * (4 * (J + 1) ^ 2) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    exact_mod_cast h

/-- Section 4, proof of (3). A putative energy below `rate d` determines
a single thinning depth `J` and projection degree `k` meeting all three
numerical requirements of the comparison. -/
private lemma energy_parameters (d : ℕ) (hd : 1 ≤ d) {E : ℝ} (hsmall : E < rate d) :
    ∃ J k : ℕ, 2 * ((1 : ℝ) / 2) ^ J * E < 1 / 128 ∧ E / ((k : ℝ) + 1) ≤ 1 / 256 ∧
      (2 * (k : ℝ) * ((J : ℝ) + 1) - d / ((J : ℝ) + 1)) / 2 ^ J ≤ -(1 / 2) := by
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := params d hd
  obtain ⟨k, hk1, hk2⟩ := projection_cut d J
  have hm : (1 : ℝ) ≤ (J : ℝ) + 1 := by simp
  have ht : (0 : ℝ) < 2 ^ J := by positivity
  have ha : (2 : ℝ) ^ J * ((J : ℝ) + 1) ≤ d := by exact_mod_cast hJ1
  have hb : (d : ℝ) < 4 * 2 ^ J * ((J : ℝ) + 1) := by exact_mod_cast hJ2
  have hc : (J : ℝ) + 1 ≤ (Nat.log 2 d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJ3
  have hE : E < d / (1024 * ((J : ℝ) + 1) ^ 2) := by
    refine hsmall.trans_le ?_
    unfold rate
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num))
  refine ⟨J, k, ?_⟩
  rw [show ((1 : ℝ) / 2) ^ J = 1 / 2 ^ J by rw [one_div, one_div, inv_pow]]
  exact arith hm ht (Nat.cast_nonneg k) ha hb hE hk1 hk2

/-- Section 4, (8) (`near`). For a unit input, Parseval identifies the
Fourier sum in `noise_gap` with the loss from the initial pairing of one. -/
private lemma near_pairing {p u : ℝ} (hp : 2 ≤ p) (f : Point n → ℝ)
    (hm : moment p f = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - mean (fun x => noise (1 - u) f x * signedPower (p - 1) (f x)) ≤
      2 * u * energy (fun x => signedPower (p / 2) (f x)) := by
  have hp0 : p ≠ 0 := by linarith
  have hpair : mean (fun x => f x * signedPower (p - 1) (f x)) = 1 := by
    simp_rw [mul_signedPower hp0]
    exact hm
  have hgap := noise_gap hp f hu0 hu1
  have heq : ∑ S : Finset (Fin n), (1 - (1 - u) ^ S.card) *
        (coeff f S * coeff (fun x => signedPower (p - 1) (f x)) S) =
      mean (fun x => f x * signedPower (p - 1) (f x)) -
      mean (fun x => noise (1 - u) f x * signedPower (p - 1) (f x)) := by
    rw [parseval, noise_pair, ← sum_sub_distrib]
    exact sum_congr rfl (by intros; ring)
  rwa [heq, hpair] at hgap

/-- Section 4, application of (6) (`decay`) in the proof of (3).
At the chosen depth a degree-`k` test with squared norm at most one
gives a noisy pairing bounded above by `2/3`. -/
private lemma projected_pairing_le {p : ℝ} (hp : 2 ≤ p) (d k J : ℕ) (f g : Point n → ℝ)
    (ht : tail d f) (hf : moment p f ≤ 1) (hg : mean (fun x => g x ^ 2) ≤ 1)
    (hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0)
    (hdecay : (2 * (k : ℝ) * ((J : ℝ) + 1) - d / ((J : ℝ) + 1)) / 2 ^ J ≤ -(1 / 2)) :
    mean (fun x => noise (1 - ((1 : ℝ) / 2) ^ J) f x * signedPower (2 - 2 / p) (g x))
      ≤ 2 / 3 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith)).mpr rfl
  have hsq : (2 - 2 / p) * (p / (p - 1)) = 2 := by field_simp
  have hthin := thin_apply hp hpq hsq d k J f g hf hg hk ht
  have hbound := hthin.trans ((Real.exp_le_exp.mpr hdecay).trans exp_neg_half)
  rw [noise_pair]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hbound)
  exact sum_congr rfl (by intros; ring)

/-- Section 4, opening identity for (8) (`near`). Express Φ as the same
signed power of `H` that occurs in the projected test of (6). -/
private lemma norming_power {p : ℝ} (hp : 2 ≤ p) (v : ℝ) :
    signedPower (2 - 2 / p) (signedPower (p / 2) v) = signedPower (p - 1) v := by
  have hp0 : p ≠ 0 := by linarith
  rw [signedPower_signedPower, show p / 2 * (2 - 2 / p) = p - 1 by field_simp]

/-- Section 4, proof of (3) (`energy`) with `≥` as stated in Section 8.
The pairing against Φ loses less than `1/128` by (8). Replacing Φ by
the projected test costs at most `1/4`, contradicting the `2/3` bound
from (6). -/
theorem energy_normalized {p : ℝ} (hp : 2 ≤ p) (d : ℕ) (hd : 1 ≤ d) (f : Point n → ℝ)
    (ht : tail d f) (hm : moment p f = 1) :
    rate d ≤ energy (fun x => signedPower (p / 2) (f x)) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨J, k, hnear, hdist, hdecay⟩ := energy_parameters d hd hcon
  let H := fun x => signedPower (p / 2) (f x)
  let g := low k H
  have hH : mean (fun x => H x ^ 2) = 1 := by
    unfold H
    simp_rw [signedPower_sq]
    exact hm
  have hg : mean (fun x => g x ^ 2) ≤ 1 := (low_sq k H).trans hH.le
  have hk : ∀ S : Finset (Fin n), k < S.card → coeff g S = 0 := by
    intro S hS
    unfold g
    rw [coeff_low, if_neg (not_le.mpr hS)]
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
  have hu1 : ((1 : ℝ) / 2) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hΦ := (near_pairing hp f hm hu0 hu1).trans_lt hnear
  have htest := projected_pairing_le hp d k J f g ht hm.le hg hk hdecay
  have herr := proj_bound hp rfl (sub_nonneg.mpr hu1)
    (by linarith : 1 - ((1 : ℝ) / 2) ^ J ≤ 1) f H g hm.le hH.le hg ((low_dist k H).trans hdist)
  have hcomp : ∀ x, signedPower (2 - 2 / p) (H x) = signedPower (p - 1) (f x) :=
    fun x => norming_power hp (f x)
  simp_rw [hcomp, mul_sub, mean_sub] at herr
  linarith only [hΦ, htest, herr]

/-- Section 5, homogeneity step from (3) to (1). Normalizing the input
preserves the tail and divides its nonlinear energy by its original
`p`-th moment. -/
private lemma normalize_tail {p : ℝ} (hp : 2 ≤ p) {d : ℕ} (f : Point n → ℝ)
    (ht : tail d f) (hpos : 0 < moment p f) :
    ∃ g : Point n → ℝ, tail d g ∧ moment p g = 1 ∧
      energy (fun x => signedPower (p / 2) (g x)) =
        (moment p f)⁻¹ * energy (fun x => signedPower (p / 2) (f x)) := by
  have hp0 : p ≠ 0 := by linarith
  have hcpos : 0 < moment p f ^ (-(1 / p)) := Real.rpow_pos_of_pos hpos _
  have hcp : (moment p f ^ (-(1 / p))) ^ p = (moment p f)⁻¹ := by
    rw [← Real.rpow_mul hpos.le, show -(1 / p) * p = -1 by field_simp]
    exact Real.rpow_neg_one _
  generalize moment p f ^ (-(1 / p)) = c at hcpos hcp
  have hm' : moment p (fun x => c * f x) = 1 := by
    have e : moment p (fun x => c * f x) = c ^ p * moment p f := by
      unfold moment
      simp_rw [abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _)]
      rw [mean_mul_left]
    rw [e, hcp]
    exact inv_mul_cancel₀ hpos.ne'
  have ht' : tail d (fun x => c * f x) := by
    intro S hS
    rw [coeff_smul, ht S hS, mul_zero]
  refine ⟨fun x => c * f x, ht', hm', ?_⟩
  simp_rw [signedPower_smul hcpos]
  unfold energy
  simp_rw [coeff_smul, mul_pow, rpow_half_sq hcpos.le, hcp]
  rw [mul_sum]
  exact sum_congr rfl (by intros; ring)

/-- Section 8, `HeatCube.EnergyBound`. The homogeneous scalar form of (3)
used in Section 5 to prove the generator pairing in Theorem 1, (1). -/
theorem energyBound : EnergyBound := by
  intro n d p f hd hp ht
  have hM0 : 0 ≤ moment p f := mean_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hM0 with h0 | hpos
  · rw [← h0, mul_zero]
    exact energy_nonneg _
  · obtain ⟨g, ht', hm', he⟩ := normalize_tail hp f ht hpos
    have key := energy_normalized hp d hd g ht' hm'
    rw [he] at key
    have h := mul_le_mul_of_nonneg_right key hpos.le
    rwa [mul_comm (moment p f)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h

#print axioms energyBound

end
end HeatCube
