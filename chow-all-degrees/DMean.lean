import DRowsTarget

/-! Conditional means on a fixed set of coordinates. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem avg_const (c : ℝ) : avg (fun _ : Cube ι => c) = c := by
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem avg_mono {f g : Cube ι → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_scale (c : ℝ) (f : Cube ι → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_add (f g : Cube ι → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Cube ι → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_comm (f : Cube ι → Cube ι → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_cond (H : Finset ι) (f : Cube ι → ℝ) : avg (cond H f) = avg f := by
  let e (z : Cube ι × Cube ι) := (mix H z.1 z.2, mix H z.2 z.1)
  have he : Function.Involutive e := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ H <;> simp [e, mix, hi]
  have h := he.bijective.sum_comp (fun z => f z.1)
  simp only [Fintype.sum_prod_type, e] at h
  simp only [avg, cond, ← sum_div, h, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem cond_iter {H K : Finset ι} (h : H ⊆ K) (f : Cube ι → ℝ) :
    cond H (cond K f) = cond H f := by
  funext x
  have he (y z : Cube ι) : mix K (mix H x y) z = mix H x (mix K y z) := by
    funext i
    by_cases hi : i ∈ H
    · simp [mix, hi, h hi]
    · simp [mix, hi]
  simp only [cond, he]
  exact avg_cond K (fun y => f (mix H x y))

theorem cond_const (H : Finset ι) (c : ℝ) (x : Cube ι) :
    cond H (fun _ => c) x = c := avg_const c

theorem cond_mix (H : Finset ι) (f : Cube ι → ℝ) (x y : Cube ι) :
    cond H f (mix H x y) = cond H f x := by
  have he (z : Cube ι) : mix H (mix H x y) z = mix H x z := by
    funext i
    by_cases hi : i ∈ H <;> simp [mix, hi]
  simp only [cond, he]

theorem cond_wt (H : Finset ι) {f : Cube ι → ℝ} (hf : wt f) : wt (cond H f) := by
  intro x
  constructor
  · rw [← cond_const H 0 x]
    exact avg_mono fun _ => (hf _).1
  · rw [← cond_const H 1 x]
    exact avg_mono fun _ => (hf _).2

end
end Chow.Deg
