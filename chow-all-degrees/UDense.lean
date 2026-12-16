import VTarget

/-!
Repeated tensoring suppresses the mass of the exceptional region under
one measure and of its complement under the other. Truncating at unit
scale gives a dense witness with an explicit degree threshold.
-/
namespace Hierarchy
noncomputable section
open Finset
namespace DenseProof

private theorem powers (hb : TiltBase) (ht : Tensor) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p f u h : Cube ι → ℝ),
      Tilt d p f u h := by
  induction d, hd using Nat.le_induction with
  | base => exact hb
  | succ d _ ih =>
    obtain ⟨ι, _, _, p, f, u, h, h₁⟩ := ih
    obtain ⟨κ, _, _, P, F, U, H, h₂⟩ := hb
    exact ⟨ι ⊕ κ, inferInstance, inferInstance, _, _, _, _, ht ι κ d 1 p f u h P F U H h₁ h₂⟩

private theorem decay (N d : ℕ) (hd : 28*(N+1) ≤ d) :
    (39/40:ℝ)^d ≤ eps N / 2 := by
  calc
    _ ≤ (39/40:ℝ)^(28*(N+1)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    _ ≤ (1/2:ℝ)^(N+1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [div_pow, one_pow, eps, pow_succ, div_div]

private def keep (z : ℝ) : ℝ := if z ≤ 1 then 1 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {p f u h : Cube ι → ℝ}

private theorem kept_mass (ht : Tilt d p f u h) :
    1 ≤ avg (fun x => |f x * keep (u x)|) + (39/40:ℝ)^d := by
  have hpt (x : Cube ι) : 1 ≤ |f x * keep (u x)| + u x := by
    rw [abs_mul, ht.sign x, one_mul, keep]
    split
    · rw [abs_one]
      exact le_add_of_nonneg_right (ht.pos x).le
    · rw [abs_zero, zero_add]
      exact le_of_not_ge (by assumption)
  apply le_trans _ (add_le_add_right ht.first _)
  rw [← Switch.avg_const (ι := ι) 1, avg, avg, avg, ← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => hpt x) (by positivity)

private theorem coefficient (ht : Tilt d p f u h) :
    |avg (fun x => h x * keep (u x))| ≤ (39/40:ℝ)^d := by
  have hn : 0 ≤ avg (fun x => h x * keep (u x)) := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x _
    exact mul_nonneg (ht.nonneg x) (by unfold keep; split <;> norm_num)
  rw [abs_of_nonneg hn]
  apply le_trans _ ht.second
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold keep
  split
  next hle =>
    rw [mul_one, le_div_iff₀ (ht.pos x)]
    exact mul_le_of_le_one_right (ht.nonneg x) hle
  next =>
    rw [mul_zero]
    exact div_nonneg (ht.nonneg x) (ht.pos x).le

private theorem extract (ht : Tilt d p f u h) (N : ℕ)
    (hsmall : (39/40:ℝ)^d ≤ eps N / 2) : Strong d (1-eps N / 2) (eps N / 2) := by
  let c := avg (fun x => h x * keep (u x))
  let D (x : Cube ι) := f x * keep (u x)
  let R (x : Cube ι) := c * f x
  refine ⟨ι, inferInstance, inferInstance, p, D, R, ht.poly, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : u x ≤ 1
    · simpa only [D, keep, if_pos h, mul_one, ht.sign x] using
        (show (1:ℝ) ≤ 1 ∧ (f x ≠ 0 → 0 < p x * f x) from ⟨le_rfl,fun _ => ht.strict x⟩)
    · simp [D, keep, h]
  · have hm (S : Finset ι) (hs : S.card ≤ d) :
        moment D S = moment f S * c := ht.identity keep S hs
    constructor
    · intro S hs
      rw [hm S hs.le, ht.lower S hs, zero_mul]
    · intro S hs
      rw [hm S hs, mul_comm]
      simp only [R, moment, avg, mul_assoc, ← mul_sum, mul_div_assoc]
  · have hm : 1 ≤ avg (fun x => |D x|) + (39/40:ℝ)^d := kept_mass ht
    linarith only [hm, hsmall]
  · intro x
    rw [show R x = c * f x from rfl, abs_mul, ht.sign x, mul_one]
    exact (coefficient ht).trans hsmall

end DenseProof

/-- Each block of 28 degrees suffices to gain a bit of precision. -/
theorem strong_dense (hb : TiltBase) (ht : Tensor) (N d : ℕ) (hd : 28*(N+1) ≤ d) :
    Strong d (1-eps N / 2) (eps N / 2) := by
  obtain ⟨ι, _, _, p, f, u, h, hw⟩ := DenseProof.powers hb ht d (by omega)
  exact DenseProof.extract hw N (DenseProof.decay N d hd)

theorem dense_from (hb : TiltBase) (ht : Tensor) (N d : ℕ) (hd : 28*(N+1) ≤ d) :
    Witness d 1 N := by
  obtain ⟨ι, _, _, p, D, R, hp, ha, hr, hm, hs⟩ := strong_dense hb ht N d hd
  refine ⟨ι, inferInstance, inferInstance, p, D, R, hp, ha, hr, ?_, hs⟩
  have he : eps N ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rw [show eps 1 = 1/2 by norm_num [eps]]
  linarith only [hm, he]

theorem dense : TiltBase → Tensor → Dense := by
  intro hb ht N
  exact ⟨28*(N+1), dense_from hb ht N⟩

#print axioms Hierarchy.dense
end
end Hierarchy
