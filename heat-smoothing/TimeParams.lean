import TimeTest
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Choosing the time and degree in the output test

For the refinement in `time.md`, §2, choose the dyadic noise level from the
available time. The paper `heat.tex`, §4, instead chooses it from the tail order.
When the order is small, Theorem 1 already gives the required decay. For larger
orders the same projection cutoff as in §4 leaves room for a weighted moment
comparison over one heat step.
-/

namespace HeatCube
noncomputable section

/-- The factor `W(t)` in `time.md`, (1), used alongside `L(d)` in `heat.tex`, §1,
Theorem 1. Only positive times occur in the bound. -/
def clockLog (t : ℝ) : ℝ := 1 + max 0 (Real.log (1/t) / Real.log 2)

/-- The logarithmic factor in `time.md`, (1), is at least one, just as `L(d)` is
for positive `d` in `heat.tex`, §1, (1) (`pair`). This keeps the minimum positive. -/
lemma clockLog_one (t : ℝ) : 1 ≤ clockLog t := le_add_of_nonneg_right (le_max_left _ _)

/-- Conversion used in `time.md`, §2, when integrating (3). The heat time associated
to noise retention `1 - u` in `heat.tex`, §1, Theorem 1, (2) (`heat`), is at
most twice the erasure probability in this range. -/
private lemma noiseTimeUpper {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1/4) :
    -Real.log (1-u) ≤ 2*u := by
  have hru : 0 < 1-u := by linarith
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hru)).trans ?_
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hru]
  nlinarith

/-- Cube choice of the step from `time.md`, §2, for (1), extended to `t ≥ 1`
by using `J = 2` there. The step fits in the last half of the interval and
has exactly the dyadic multiplier in `heat.tex`, §3, (6) (`decay`). -/
lemma dyadicTime {t : ℝ} (ht : 0 < t) :
    ∃ (J : ℕ) (τ : ℝ), (J:ℝ)+1 ≤ 4 * clockLog t ∧
      0 ≤ τ ∧ τ ≤ t/2 ∧ τ ≤ 2 / (2:ℝ)^J ∧ Real.exp (-τ) = 1 - (1/2:ℝ)^J := by
  let r := max 0 (Real.log (1/t) / Real.log 2)
  let l := ⌈r⌉₊
  let J := l + 2
  have hr : 0 ≤ r := le_max_left _ _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : 1/t ≤ (2:ℝ)^l := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ h2).mp ((le_max_right _ _).trans (Nat.le_ceil r))
  have hb : (4:ℝ) ≤ 2^J := by
    dsimp [J]
    rw [pow_add]
    nlinarith [show (1:ℝ) ≤ 2^l by exact_mod_cast (Nat.one_le_two_pow (n := l))]
  let u := (1/2:ℝ)^J
  have hu : u = 1/2^J := by unfold u; rw [one_div, inv_pow, one_div]
  have hu0 : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1/4 := by
    rw [hu]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hu2 : u ≤ t/4 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp [J]
    rw [pow_add]
    have h := (div_le_iff₀ ht).mp hpow
    linarith
  have hru : 0 < 1-u := by linarith
  have hlog := noiseTimeUpper hu0 hu1
  have halfWindow : -Real.log (1-u) ≤ t/2 := by linarith
  refine ⟨J,-Real.log (1-u), ?_, ?_, halfWindow, ?_, ?_⟩
  · change ((l+2:ℕ):ℝ)+1 ≤ 4*(1+r)
    push_cast
    have hl : (l:ℝ) < r+1 := Nat.ceil_lt_add_one hr
    linarith
  · exact neg_nonneg.mpr (Real.log_nonpos hru.le (by linarith))
  · exact hlog.trans_eq (by rw [hu]; ring)
  · rw [neg_neg,Real.exp_log hru]

/-- Auxiliary comparison for `time.md`, §2, (1). When the time-based choice of
`J` leaves too little degree for the output test, the loss `L(d)` in `heat.tex`,
§1, (2) (`heat`), is at most `4(J+1)`. -/
lemma smallDegree {J d : ℕ} (hd : 1 ≤ d)
    (h : (d:ℝ) < 4 * 2^J * ((J:ℝ)+1)) :
    (Nat.log 2 d : ℝ) + 1 ≤ 4*((J:ℝ)+1) := by
  have hh : d < 4 * 2^J * (J+1) := by exact_mod_cast h
  have hj : J+1 ≤ 2^J := Nat.lt_two_pow_self
  have hpow : 2^(Nat.log 2 d) < 2^(2*J+2) :=
    (Nat.pow_log_le_self 2 (by omega : d ≠ 0)).trans_lt (hh.trans_le (by
      rw [pow_add, two_mul, pow_add]
      nlinarith [Nat.mul_le_mul_left (4*2^J) hj]))
  have hJ : Nat.log 2 d < 2*J+2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact_mod_cast (show Nat.log 2 d + 1 ≤ 4*(J+1) by omega)

/-- The energy threshold from `heat.tex`, §4, proof of (3) (`energy`), with
`m = J + 1` chosen from time as in `time.md`, §2. -/
def localEnergy (d J : ℕ) := (d:ℝ)/(1024*((J:ℝ)+1)^2)

/-- Cutoff for the finite variant of `time.md`, §1, (4). With the choice
`k = ⌊d/(4m²)⌋` of `heat.tex`, §4, the projection error is small enough for the
output test. The exponent in §3, (6) (`decay`), is at most `-1/2 - ατ`. -/
lemma timeCut (d J : ℕ) {τ α : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 / (2:ℝ)^J)
    (hα : α ≤ localEnergy d J) (hd : 4 * (2:ℝ)^J * ((J:ℝ)+1) ≤ d) :
    ∃ k : ℕ, localEnergy d J / (k+1:ℝ) ≤ 1/256 ∧
      (2 * (k:ℝ) * ((J:ℝ)+1) - d / ((J:ℝ)+1)) / 2^J ≤ -(1/2) - α*τ := by
  let m := (J:ℝ)+1
  have hm : 1 ≤ m := by unfold m; simp
  have hm0 : 0 < m := by linarith
  let k := ⌊(d:ℝ) / (4*m^2)⌋₊
  have hk : (k:ℝ) ≤ (d:ℝ) / (4*m^2) := Nat.floor_le (by positivity)
  have hk' : (d:ℝ) < ((k:ℝ)+1) * (4*m^2) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hE : localEnergy d J = (d:ℝ)/(1024*m^2) := rfl
  refine ⟨k,?_,?_⟩
  · rw [hE, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    linarith
  · have cutoffCost : (k:ℝ)*m ≤ d/m/4 :=
      (mul_le_mul_of_nonneg_right hk hm0.le).trans_eq (by field_simp)
    have tailGain : 4*(2:ℝ)^J ≤ d/m := (le_div_iff₀ hm0).mpr hd
    have he : localEnergy d J ≤ d/m/1024 := by
      rw [hE, show (d:ℝ)/m/1024 = d/(m*1024) by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have weightCost : α * τ * 2^J ≤ d/m/1024*2 := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hα.trans he) (by positivity)).trans
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hτ) (by positivity))
    change (2 * (k:ℝ) * m - d / m) / 2^J ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith [show (0:ℝ) < 2 ^ J by positivity]
end
end HeatCube
