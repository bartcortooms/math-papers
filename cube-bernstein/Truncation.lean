import Walsh
import Resolvent
import Extraction

/-! On an N-point circle we solve the resolvent equation for the modified
    input (I - (R lap)^N) f. The first coefficient is exactly R lap f. -/
namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def modified (d : ℕ) (a : Finset I → ℂ) (R : ℝ) (N : ℕ) (x : Point I) : ℂ :=
  ∑ s : Finset I with s.card ≤ d, (1 - ((R : ℂ) * (s.card : ℂ)) ^ N) * (a s * walsh s x)

theorem truncate_bound (H : EnergyEstimate) (r d : ℕ) (a : Finset I → ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hA : 2 * R * (4 * (2*(r : ℝ)+1) * d) = 1)
    (N : ℕ) (hN : 1 < N) (ω : ℂ)
    (hw : ‖ω‖ = 1) (hn : ω ^ N = 1)
    (hp : ∀ j : ℕ, 0 < j → j < N → ω ^ j ≠ 1) :
    R ^ (4*r+2) * moment (4*r+2)
      (lap (fun x => ∑ s : Finset I with s.card ≤ d, a s * walsh s x)) ≤
      2 ^ (4*r+2) * moment (4*r+2) (modified d a R N) := by
  let t (s : Finset I) := (R : ℂ) * (s.card : ℂ)
  let c (z : ℂ) (s : Finset I) := (∑ j ∈ range N, (t s * z) ^ j) * a s
  let g (z : ℂ) (x : Point I) := ∑ s : Finset I with s.card ≤ d, c z s * walsh s x
  have he (z : ℂ) (hz : z^N = 1) (x : Point I) :
      g z x - (R : ℂ) * z * lap (g z) x = modified d a R N x := by
    unfold g modified
    rw [lap_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    have hgeo := geom_sum_mul_neg (t s * z) N
    rw [mul_pow, hz, mul_one] at hgeo
    change _ = (1 - t s ^ N) * _
    rw [← hgeo]
    unfold c t
    ring
  conv_lhs => rw [← Complex.norm_of_nonneg hR, ← moment_mul]
  apply circle r g _ _ N ω (by omega) hw
  · intro i _
    have hpow : (ω ^ i)^N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]
    apply resolvent H r d (g (ω^i)) _ ((R : ℂ) * ω^i)
      ⟨c (ω^i), fun _ => rfl⟩ (he (ω^i) hpow)
    rw [norm_mul, norm_pow, hw, one_pow, mul_one, Complex.norm_of_nonneg hR]
    exact hA
  · intro x
    unfold g
    simp only [lap_sum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    have aux (i : ℕ) :
        conj (ω ^ i) * (c (ω ^ i) s * walsh s x) =
        (conj (ω ^ i) * (∑ j ∈ range N, (t s * ω ^ i) ^ j)) * (a s * walsh s x) := by
      unfold c
      ring
    simp only [aux, ← sum_mul]
    rw [extract N hN ω hw hn hp]
    unfold t
    ring

#print axioms truncate_bound
end
end CubeBernstein
