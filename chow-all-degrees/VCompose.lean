import VTarget
import HierarchyStep

/-!
Use the half-weight selector with the old discrepancy and representative
divided by 2c. Multiplying its output by 2c leaves the inactive branch
unchanged. On the active branches the correction uses at most 1-c.
-/
namespace Hierarchy
noncomputable section
open Switch Finset

variable {ι κ : Type}

private lemma active_limit {r a c u : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hr : |r| ≤ (1-c)*a) (hu : |u| ≤ 1) :
    |2*c * (u/2 - r/(2*c) * |u| / a)| ≤ 1 := by
  have hcorr : |r * |u| / a| ≤ (1-c)*|u| := by
    rw [abs_div, abs_of_pos ha, abs_mul, abs_abs, div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg u)]
  rw [show 2*c * (u/2 - r/(2*c) * |u| / a) = c*u - r*|u|/a by field_simp]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos hc]
  linarith only [hcorr, hu]

private lemma packet_limit {w r a c u : ℝ} (s : Cube Bool) (ha : 0 < a) (hc : 0 < c)
    (hw : |w| ≤ 1) (hr : |r| ≤ (1-c)*a) (hu : |u| ≤ 1) :
    |2*c * packet (w/(2*c)) (r/(2*c)) u a s| ≤ 1 := by
  rcases t_cases s with ht | ht | ht
  · have h : 2*c ≠ 0 := by positivity
    simpa [packet, off, on, ht, mul_div_cancel₀ _ h] using hw
  · simpa [packet, off, on, ht] using active_limit ha hc hr hu
  · simpa [packet, off, on, ht] using active_limit (u := -u) ha hc hr
      (by rw [abs_neg]; exact hu)

private lemma scaled_alignment {p D : Cube ι → ℝ} (h : Aligned p D)
    {b : ℝ} (hb : 1 ≤ b) : Aligned p (fun x => D x / b) := by
  have hpos : 0 < b := zero_lt_one.trans_le hb
  intro x
  constructor
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact (h x).1.trans hb
  · intro hn
    rw [← mul_div_assoc]
    exact div_pos ((h x).2 (fun hz => hn (by simp [hz]))) hpos

private lemma output_limit {V : Cube κ → ℝ} {e c : ℝ}
    (hc : 0 < c) (he : ∀ y, |V y| ≤ e) (x : Cube (Inputs ι κ)) :
    |2*c * errorPart ι V x| ≤ c*e := by
  have hy := he ((x ∘ Sum.inl) ∘ Sum.inr)
  have ht : |t (x ∘ Sum.inr)| ≤ 1 := by
    rcases t_cases (x ∘ Sum.inr) with h | h | h <;> rw [h] <;> norm_num
  simp only [errorPart, join, one_mul, abs_mul, abs_div, abs_of_pos hc,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (mul_le_of_le_one_right (abs_nonneg (V ((x ∘ Sum.inl) ∘ Sum.inr))) ht).trans hy
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

variable [Fintype ι] [DecidableEq ι]

private lemma input_residual {D R : Cube ι → ℝ} {d : ℕ} (h : Residual d D R) (b : ℝ) :
    Residual d (fun x => D x / b) (fun x => R x / b) := by
  constructor
  · intro S hs
    rw [moment_div, h.1 S hs, zero_div]
  · intro S hs
    rw [moment_div, moment_div, h.2 S hs]

private lemma moment_times (D : Cube ι → ℝ) (b : ℝ) (S : Finset ι) :
    moment (fun x => b * D x) S = b * moment D S := by
  simp only [moment, avg, mul_assoc, ← mul_sum, mul_div_assoc]

private lemma output_residual {D R : Cube ι → ℝ} {d : ℕ} (h : Residual d D R) (b : ℝ) :
    Residual d (fun x => b * D x) (fun x => b * R x) := by
  constructor
  · intro S hs
    rw [moment_times, h.1 S hs, mul_zero]
  · intro S hs
    rw [moment_times, moment_times, h.2 S hs]

variable [Fintype κ] [DecidableEq κ]

private lemma output_mass (D R : Cube ι → ℝ) (U : Cube κ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : ∀ x, |R x / (2*c)| ≤ a/2) :
    avg (fun x => |2*c * discrepancy (fun z => D z/(2*c)) (fun z => R z/(2*c)) U a x|) =
      avg (fun x => |D x|)/2 + c*avg (fun y => |U y|)/2 := by
  have hb : 0 < 2*c := by positivity
  have h₁ (F : Cube (Inputs ι κ) → ℝ) :
      avg (fun x => |2*c * F x|) = 2*c * avg (fun x => |F x|) := by
    simp only [avg, abs_mul, abs_of_pos hc, abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← mul_sum, mul_div_assoc]
  have h₂ : avg (fun x => |D x / (2*c)|) = avg (fun x => |D x|)/(2*c) := by
    simp only [avg, abs_div, abs_of_pos hb, ← sum_div, div_right_comm]
  rw [h₁, mass _ _ _ ha hr, h₂]
  field_simp
  ring

theorem strong_composition : StrongComposition := by
  intro d μ δ a e c old fresh ha hc hc' hδ
  obtain ⟨ι, _, _, p, D, R, hp, hal, hrs, hmass, hr⟩ := old
  obtain ⟨κ, _, _, h, U, V, hh, hu, hv, hmassU, herr⟩ := fresh
  let A := avg (fun y => |U y|)
  have hA : 0 < A := ha.trans_le hmassU
  have hpos : 0 < c := by linarith
  have hb : 1 ≤ 2*c := by linarith
  have hrA (x : Cube ι) : |R x| ≤ (1-c)*A :=
    (hr x).trans (hδ.trans (mul_le_mul_of_nonneg_left hmassU (sub_nonneg.mpr hc')))
  have hr' (x : Cube ι) : |R x / (2*c)| ≤ A/2 := by
    have hbc : 0 < 2*c := by positivity
    rw [abs_div, abs_of_pos hbc, div_le_iff₀ hbc]
    linarith only [hrA x, mul_le_mul_of_nonneg_right hc hA.le]
  obtain ⟨M, hM⟩ := compatible (scaled_alignment hal hb) hu hA hr'
  let W := discrepancy (fun z => D z/(2*c)) (fun z => R z/(2*c)) U A
  refine ⟨Inputs ι κ, inferInstance, inferInstance, combined p h M, fun z => 2*c * W z,
    fun z => 2*c * errorPart ι V z, hom_combined M hp hh, ?_,
    output_residual (new_residual (input_residual hrs (2*c)) hv rfl hA) (2*c),
    ?_, output_limit hpos herr⟩
  · intro z
    constructor
    · unfold W
      rw [packet_eq]
      exact packet_limit (z ∘ Sum.inr) hA hpos (hal ((z ∘ Sum.inl) ∘ Sum.inl)).1
        (hrA ((z ∘ Sum.inl) ∘ Sum.inl)) (hu ((z ∘ Sum.inl) ∘ Sum.inr)).1
    · intro hn
      rw [mul_left_comm]
      exact mul_pos (by positivity) ((hM z).2 (right_ne_zero_of_mul hn))
  · unfold W
    rw [output_mass D R U hA hpos hr']
    linarith only [hmass, mul_le_mul_of_nonneg_left hmassU hpos.le]

#print axioms Hierarchy.strong_composition

end
end Hierarchy
