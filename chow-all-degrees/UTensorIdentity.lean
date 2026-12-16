import USeedTarget

/-! Tilted moments on disjoint cubes. Conditioning on the right block
extracts its unweighted moment and leaves a new test of the left scale. -/
namespace Hierarchy
noncomputable section
open Finset Switch
namespace TensorProof

variable {ι κ : Type}

theorem split_set (S : Finset (ι ⊕ κ)) :
    ∃ (A : Finset ι) (B : Finset κ), S = A.disjSum B :=
  ⟨S.toLeft, S.toRight, toLeft_disjSum_toRight.symm⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p f u h : Cube ι → ℝ} {P F U H : Cube κ → ℝ} {d e : ℕ}

private theorem avg_scale (c : ℝ) (g : Cube ι → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

private theorem avg_comm (g : Cube ι → Cube κ → ℝ) :
    avg (fun x => avg (g x)) = avg (fun y => avg (fun x => g x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

private def weighted (f u : Cube ι → ℝ) (F U : Cube κ → ℝ)
    (A : Finset ι) (B : Finset κ) (φ : ℝ → ℝ) :=
  avg (fun x => avg (fun y => (f x * chi A x) * (F y * chi B y) * φ (u x * U y)))

private theorem weighted_eq (A : Finset ι) (B : Finset κ) (φ : ℝ → ℝ) :
    moment (fun z => join f F z * φ (join u U z)) (A.disjSum B) =
      weighted f u F U A B φ := by
  rw [moment, chi_join, weighted, ← avg_pair
    (fun x y => (f x * chi A x) * (F y * chi B y) * φ (u x * U y))]
  apply congrArg avg
  funext z
  unfold join
  ring

private theorem weighted_comm (A : Finset ι) (B : Finset κ) (φ : ℝ → ℝ) :
    weighted f u F U A B φ = weighted F U f u B A φ := by
  unfold weighted
  rw [avg_comm (fun x y => (f x * chi A x) * (F y * chi B y) * φ (u x * U y))]
  apply congrArg avg
  funext y
  apply congrArg avg
  funext x
  rw [mul_comm (u x), mul_comm (f x * _)]

private theorem condition_right (hR : Tilt e P F U H) (A : Finset ι) (B : Finset κ)
    (φ : ℝ → ℝ) (hb : B.card ≤ e) :
    weighted f u F U A B φ = moment F B *
      moment (fun x => f x * avg (fun y => H y * φ (u x * U y))) A := by
  conv_rhs => arg 2; unfold moment
  rw [weighted, ← avg_scale]
  apply congrArg avg
  funext x
  calc
    _ = (f x * chi A x) * moment (fun y => F y * φ (u x * U y)) B := by
      rw [moment, ← avg_scale]
      apply congrArg avg
      funext y
      ring
    _ = _ := by
      rw [hR.identity (fun v => φ (u x * v)) B hb]
      ring

private theorem density (φ : ℝ → ℝ) :
    avg (fun x => h x * avg (fun y => H y * φ (u x * U y))) =
      avg (fun z => join h H z * φ (join u U z)) := by
  have hp := avg_pair (fun x y => h x * (H y * φ (u x * U y)))
  simp only [avg_scale] at hp
  rw [← hp]
  simp only [join, mul_assoc]

theorem identity (hL : Tilt d p f u h) (hR : Tilt e P F U H)
    (φ : ℝ → ℝ) (A : Finset ι) (B : Finset κ) (hc : A.card + B.card ≤ d+e) :
    moment (fun z => join f F z * φ (join u U z)) (A.disjSum B) =
      moment (join f F) (A.disjSum B) * avg (fun z => join h H z * φ (join u U z)) := by
  rw [weighted_eq, moment_join]
  by_cases hb : B.card ≤ e
  · rw [condition_right hR A B φ hb]
    by_cases ha : A.card ≤ d
    · rw [hL.identity (fun v => avg (fun y => H y * φ (v * U y))) A ha, density φ]
      ring
    · rw [hR.lower B (by omega), zero_mul, mul_zero, zero_mul]
  · have ha : A.card < d := by omega
    rw [weighted_comm, condition_right hL B A φ ha.le, hL.lower A ha, zero_mul,
      zero_mul, zero_mul]

theorem avg_nonneg {g : Cube ι → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (sum_nonneg fun x _ => hg x) (by positivity)

end TensorProof
open TensorProof

theorem tensor : Tensor := by
  intro ι κ _ _ _ _ d e p f u h P F U H hL hR
  refine ⟨homogeneous_join hL.poly hR.poly, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [join, join, mul_mul_mul_comm]
    exact mul_pos (hL.strict _) (hR.strict _)
  · intro z
    rw [join, abs_mul, hL.sign, hR.sign, one_mul]
  · exact fun _ => mul_pos (hL.pos _) (hR.pos _)
  · exact fun _ => mul_nonneg (hL.nonneg _) (hR.nonneg _)
  · intro S hs
    obtain ⟨A, B, rfl⟩ := split_set S
    rw [card_disjSum] at hs
    rw [moment_join]
    by_cases h : A.card < d
    · rw [hL.lower A h, zero_mul]
    · rw [hR.lower B (by omega), mul_zero]
  · intro φ S hs
    obtain ⟨A, B, rfl⟩ := split_set S
    rw [card_disjSum] at hs
    exact TensorProof.identity hL hR φ A B hs
  · rw [avg_join, pow_add]
    exact mul_le_mul hL.first hR.first (avg_nonneg fun x => (hR.pos x).le) (by positivity)
  · have he : (fun z => join h H z / join u U z) =
        join (fun x => h x / u x) (fun y => H y / U y) := by
      funext z
      simp only [join, div_mul_div_comm]
    rw [he, avg_join, pow_add]
    exact mul_le_mul hL.second hR.second
      (avg_nonneg fun x => div_nonneg (hR.nonneg x) (hR.pos x).le) (by positivity)

#print axioms Hierarchy.tensor

end
end Hierarchy
