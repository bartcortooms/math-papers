import QFinalTarget
import ChowAnti

/-! The exact second moment of a symmetric quadratic with zero diagonal.
Toggling one bit converts a row contribution to the second moment of a
linear form on the remaining coordinates. -/
namespace Chow.Q.SplitProof
noncomputable section
open Finset AntiProof

variable {ι : Type}

private theorem poly_sum {σ : Type} (S : Finset σ) (f : σ → Cube ι → ℝ)
    (hf : ∀ i, Poly (f i)) : Poly (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using Poly.scale 0 (Poly.basic (ι := ι) none none)
  | @insert i S hi ih =>
    simpa only [sum_insert hi] using (Poly.add (hf i) ih)

variable [Fintype ι]

theorem poly_quad (M : ι → ι → ℝ) : Poly (quad M) := by
  have h : Poly (fun x => ∑ i, ∑ j, M i j * bit (x i) * bit (x j)) := by
    refine poly_sum _ (fun i x => ∑ j, M i j * bit (x i) * bit (x j)) fun i => ?_
    refine poly_sum _ (fun j x => M i j * bit (x i) * bit (x j)) fun j => ?_
    simp only [mul_assoc]
    exact Poly.scale _ (Poly.basic (some i) (some j))
  have he : quad M = fun x => (1/2 : ℝ) * (∑ i, ∑ j, M i j * bit (x i) * bit (x j)) := by
    funext x
    unfold quad
    ring
  rw [he]
  exact Poly.scale _ h

private theorem quad_rows (M : ι → ι → ℝ) (x : Cube ι) :
    2 * quad M x = ∑ i, bit (x i) * lin (M i) x := by
  rw [quad, mul_div_cancel₀ _ (by norm_num)]
  refine sum_congr rfl fun i _ => ?_
  rw [lin, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι]

private theorem lin_row_toggle (M : ι → ι → ℝ) (hM : valid M) (i : ι) (x : Cube ι) :
    lin (M i) (toggle i x) = lin (M i) x := by
  symm
  simpa [hM.1 i, sub_eq_zero] using lin_toggle (M i) i x

private theorem quad_toggle (M : ι → ι → ℝ) (hM : valid M) (i : ι) (x : Cube ι) :
    quad M x - quad M (toggle i x) = 2 * (bit (x i) * lin (M i) x) := by
  let t := toggle i x
  have hrow : lin (M i) t = lin (M i) x := lin_row_toggle M hM i x
  have h1 : (∑ j, (bit (x j) - bit (t j)) * lin (M j) x) =
      2 * (bit (x i) * lin (M i) x) := by
    rw [sum_eq_single i]
    · unfold t
      rw [bit_toggle]
      ring
    · intro j _ hj
      simp [t, toggle, hj]
    · simp
  have h2 : (∑ j, bit (t j) * (lin (M j) x - lin (M j) t)) =
      2 * (bit (x i) * lin (M i) x) := by
    rw [← hrow, lin, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold t
    rw [lin_toggle, hM.2 j i]
    ring
  have h3 : 2 * quad M x - 2 * quad M t =
      (∑ j, (bit (x j) - bit (t j)) * lin (M j) x) +
      ∑ j, bit (t j) * (lin (M j) x - lin (M j) t) := by
    rw [quad_rows, quad_rows, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, h2] at h3
  linarith only [h3]

private theorem row_pair (M : ι → ι → ℝ) (hM : valid M) (i : ι) :
    ∑ x, bit (x i) * lin (M i) x * quad M x =
      (Fintype.card (Cube ι) : ℝ) * energy (M i) := by
  let f (x : Cube ι) := bit (x i) * lin (M i) x * quad M x
  have hh (x : Cube ι) : f x + f (toggle i x) = 2 * (lin (M i) x * lin (M i) x) := by
    have hq : quad M (toggle i x) = quad M x - 2 * (bit (x i) * lin (M i) x) := by
      linarith only [quad_toggle M hM i x]
    unfold f
    rw [bit_toggle, lin_row_toggle M hM i x, hq]
    cases hx : x i <;> simp [bit, zi] <;> ring
  have hs := sum_congr (s₁ := univ) rfl (fun x _ => hh x)
  rw [sum_add_distrib, (toggle_bij i).sum_comp f, ← mul_sum, second] at hs
  change ∑ x, f x = _
  linarith only [hs]

theorem quad_energy (M : ι → ι → ℝ) (hM : valid M) :
    avg (fun x => (quad M x)^2) = (∑ i, ∑ j, (M i j)^2) / 2 := by
  have hp (x : Cube ι) : 2 * (quad M x)^2 = ∑ i, bit (x i) * lin (M i) x * quad M x := by
    rw [sq, ← mul_assoc, quad_rows, sum_mul]
  have hs := sum_congr (s₁ := univ) rfl (fun x _ => hp x)
  rw [← mul_sum, sum_comm] at hs
  simp only [row_pair M hM, ← mul_sum, energy] at hs
  rw [avg, div_eq_div_iff (by positivity) (by norm_num)]
  linarith only [hs]

end
end Chow.Q.SplitProof
