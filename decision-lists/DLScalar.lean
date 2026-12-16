import DLBase

/-! The final geometric sum in the bound for the high degrees. -/
namespace DL
open Finset

private theorem scalar_ratio (w d H : ℝ) (hw : 0 < w) (hH : 1 ≤ H)
    (hd : 400 * w * H^2 ≤ d) :
    2 * H / d * ((2*d + 2*w) / (10*H) + w * (10*H + 1)) ≤ 1/2 := by
  have hp : 0 < H := by linarith
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h₁ := mul_le_mul_of_nonneg_left hH hw.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  calc
    _ = ((2*d + 2*w)/5 + 2*H*w*(10*H + 1))/d := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ hdp]; linarith

private theorem scalar_geometric (n : ℕ) :
    (∑ h ∈ (range (n+1)).erase 0, (1/2 : ℝ)^h) ≤ 1 := by
  have aux (m : ℕ) : (∑ h ∈ range m, (1/2 : ℝ)^h) + 2 * (1/2 : ℝ)^m = 2 := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ, pow_succ]; linarith
  have he := sum_erase_add (range (n+1)) (fun h => (1/2 : ℝ)^h)
    (show 0 ∈ range (n+1) by simp)
  simp only [pow_zero] at he
  have hp : 0 ≤ (1/2 : ℝ)^(n+1) := by positivity
  linarith [aux (n+1)]

/-- Choose the weight in the two Fourier sums so the combined ratio is at most half. -/
theorem scalar (w d : ℕ) (hw : 1 ≤ w)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) :
    ∃ z : ℝ, 0 < z ∧
      (∑ h ∈ (range (2*w+1)).erase 0,
        (2*harm (2*w)/(d:ℝ))^h * (h.factorial : ℝ) *
          ((((2*d+2*w:ℕ):ℝ)/z + w*(z+1))^h / (h.factorial : ℝ))) ≤ 1 := by
  have hH : 1 ≤ harm (2*w) := by
    unfold harm
    have h := single_le_sum (f := fun i : ℕ => (1:ℝ) / ((i:ℝ)+1))
      (fun i _ => by positivity) (show 0 ∈ range (2*w) by simp; omega)
    simpa using h
  have hp : 0 < harm (2*w) := lt_of_lt_of_le zero_lt_one hH
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  refine ⟨10*harm (2*w), by positivity, le_trans ?_ (scalar_geometric (2*w))⟩
  apply sum_le_sum
  intro h _
  have hf : (h.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_assoc, mul_div_cancel₀ _ hf, ← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (scalar_ratio _ _ _ hw' hH hd) h

end DL
