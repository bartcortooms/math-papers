import ChowAnti
import Mathlib.Data.Real.Sqrt

/-! Rounding a bounded-energy score to integer weights at unit margin. -/
namespace Chow
noncomputable section
open Finset

namespace RoundProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem markov (a : ι → ℝ) (M : ℝ) (hM : 0 < M) :
    M^2 * prob (fun x => M ≤ |lin a x|) ≤ energy a := by
  have hn : (0 : ℝ) < Fintype.card (Cube ι) := by positivity
  rw [prob, avg, ← mul_div_assoc, div_le_iff₀ hn, mul_comm (energy a),
      ← AntiProof.second, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · next h =>
      rw [mul_one, ← sq, ← sq_abs (lin a x)]
      exact pow_le_pow_left₀ hM.le h 2
  · rw [mul_zero]
    exact mul_self_nonneg _

omit [DecidableEq ι] in
private theorem weight_energy (b : ι → ℝ) (L : ℕ) (hL : 1000 ≤ L)
    (hb : energy b ≤ (L : ℝ)^(200*L)) (M : ℝ)
    (hs : M^2 = ((Fintype.card ι : ℝ) + 1) * ((2 : ℝ)^L)^2)
    (w : ι → ℤ) (hr : energy (fun i => M * b i - (w i : ℝ)) ≤ Fintype.card ι) :
    (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 1) * (L : ℝ)^(250*L) := by
  let n := (Fintype.card ι : ℝ)
  let T := (n + 1) * (L : ℝ)^(202*L)
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl₂ : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hl₄ : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have hn : n ≤ T :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hscaled : M^2 * energy b ≤ T := by
    rw [hs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbe : 0 ≤ energy b := sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ ((L : ℝ)^L)^2 * (L : ℝ)^(200*L) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) hl₂ L) 2) hb hbe (by positivity)
      _ = (L : ℝ)^(202*L) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  calc
    _ ≤ ∑ i, (2 * M^2 * (b i)^2 + 2 * (M * b i - (w i : ℝ))^2) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (2 * M * b i - (w i : ℝ))]
    _ = 2 * (M^2 * energy b) + 2 * energy (fun i => M * b i - (w i : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_assoc]
      rfl
    _ ≤ 4 * T := by linarith only [hscaled, hr.trans hn]
    _ ≤ (L : ℝ) * T := mul_le_mul_of_nonneg_right hl₄ (by positivity)
    _ = (n + 1) * (L : ℝ)^(202*L + 1) := by
      unfold T
      rw [mul_left_comm, pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (by positivity)

end RoundProof

theorem round_witness (ι : Type) [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (L : ℕ) :
    ∃ (w : ι → ℤ) (M : ℝ), 0 < M ∧
      M^2 = ((Fintype.card ι : ℝ) + 1) * ((2 : ℝ)^L)^2 ∧
      energy (fun i => M * b i - (w i : ℝ)) ≤ Fintype.card ι ∧
      prob (fun x => 1 ≤ |lin b x - lin (fun i => (w i : ℝ)) x / M|) ≤ err L := by
  let n := (Fintype.card ι : ℝ)
  let M := Real.sqrt (n + 1) * (2 : ℝ)^L
  let w : ι → ℤ := fun i => ⌊M * b i⌋
  let r : ι → ℝ := fun i => M * b i - (w i : ℝ)
  have hM : 0 < M := by positivity
  have hs : M^2 = (n + 1) * ((2 : ℝ)^L)^2 := by
    unfold M
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hr : energy r ≤ n := by
    calc
      energy r ≤ ∑ _i : ι, (1 : ℝ)^2 := by
        refine sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (Int.fract_nonneg (M * b i)) (Int.fract_lt_one _).le 2
      _ = n := by simp [n]
  refine ⟨w, M, hM, hs, hr, ?_⟩
  have he (x : Cube ι) :
      lin r x = M * (lin b x - lin (fun i => (w i : ℝ)) x / M) := by
    rw [mul_sub, mul_div_cancel₀ _ hM.ne']
    simp only [lin, r, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  have hevent : (fun x => 1 ≤ |lin b x - lin (fun i => (w i : ℝ)) x / M|) =
      (fun x => M ≤ |lin r x|) := by
    funext x
    apply propext
    rw [he, abs_mul, abs_of_pos hM]
    constructor
    · exact le_mul_of_one_le_right hM.le
    · intro h
      apply le_of_mul_le_mul_left _ hM
      rwa [mul_one]
  rw [hevent]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
  refine (RoundProof.markov r M hM).trans (hr.trans ?_)
  rw [hs, err, mul_assoc, sq, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_one]
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem round_exists (ι : Type) [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (L : ℕ)
    (hL : 1000 ≤ L) (hb : energy b ≤ (L : ℝ)^(200*L)) :
    ∃ (w : ι → ℤ) (M : ℝ), 0 < M ∧
      (∑ i, (w i : ℝ)^2) ≤ ((Fintype.card ι : ℝ) + 1) * (L : ℝ)^(250*L) ∧
      prob (fun x => 1 ≤ |lin b x - lin (fun i => (w i : ℝ)) x / M|) ≤ err L := by
  obtain ⟨w, M, hM, hs, hr, he⟩ := round_witness ι b L
  exact ⟨w, M, hM, RoundProof.weight_energy b L hL hb M hs w hr, he⟩

#print axioms Chow.round_witness
#print axioms Chow.round_exists
end
end Chow
