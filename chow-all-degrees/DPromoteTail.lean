import DLeadingTarget
import DFiber
import DPoly

/-! The rowwise small-ball and residual estimates for §§4–5 of
`degrees.md`. The tail coordinates in each row are evaluated on a
full independent copy of the cube. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d t B D : ℕ}
    {H : Finset ι} {F : Finset (Finset ι)} {w : Cube ι → ℝ} {P : Cube ι → Prop}

/-- Fiber norms can increase by at most the reciprocal of the head mass. -/
theorem ms_fiber_bound (H : Finset ι) (r : Cube ι → ℝ) (x : Cube ι)
    (hH : H.card ≤ B) (hr : ms r ≤ (2:ℝ)^B) :
    ms (fiber H r x) ≤ (2:ℝ)^(2*B) := by
  calc
    _ ≤ (2:ℝ)^H.card * ms r := cond_le H (fun x => (r x)^2) (fun _ => sq_nonneg _) x
    _ ≤ (2:ℝ)^B * (2:ℝ)^B := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) hH) hr
      (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [← pow_add, two_mul]

/-- The residual cost used both in promotion and when the last
tail-degree consists of slopes. -/
theorem ms_frame (Y : Frame H F w D P) (r : Cube ι → ℝ)
    (g : ↥Y.S → Cube ι → ℝ) (T : ℝ) (hr : ms r ≤ (2:ℝ)^B)
    (hg : ∀ i, ms (g i) ≤ T) :
    ms (fun x => r x + ∑ i : ↥Y.S, ((Y.num i x:ℝ) / Y.den i) * g i x) ≤
      2*(2:ℝ)^B + 2*(Y.S.card:ℝ)^2 * ((rangeBound F.card)^2 * T) := by
  let c (x : Cube ι) (i : ↥Y.S) := (Y.num i x:ℝ) / Y.den i
  let L : ℝ := Y.S.card * (rangeBound F.card)^2
  have hn : 0 ≤ L := by unfold L; positivity
  have hsum (x : Cube ι) : (∑ i, (c x i)^2) ≤ L := by
    calc
      _ ≤ ∑ _i : ↥Y.S, (rangeBound F.card)^2 := by
        apply sum_le_sum
        intro i _
        apply sq_le_sq.mpr
        unfold c
        rw [abs_div]
        exact ((div_le_self (abs_nonneg _) (Y.denom i)).trans
          (Y.bound i x)).trans (le_abs_self _)
      _ = _ := by simp [L]
  have hc (x : Cube ι) : (∑ i, c x i * g i x)^2 ≤ L * ∑ i, (g i x)^2 :=
    (sum_mul_sq_le_sq_mul_sq univ (c x) (fun i => g i x)).trans
      (mul_le_mul_of_nonneg_right (hsum x) (by positivity))
  have havg : avg (fun x => ∑ i, (g i x)^2) ≤ Y.S.card * T := by
    calc
      _ = ∑ i, ms (g i) := by
        unfold avg ms
        rw [sum_comm, sum_div]
        rfl
      _ ≤ ∑ _i : ↥Y.S, T := sum_le_sum fun i _ => hg i
      _ = _ := by simp
  calc
    _ ≤ avg (fun x => 2 * (r x)^2 + (2*L) * ∑ i, (g i x)^2) := by
      apply avg_mono
      intro x
      change (r x + ∑ i, c x i * g i x)^2 ≤ _
      nlinarith only [sq_nonneg (r x - ∑ i, c x i * g i x), hc x]
    _ = 2 * ms r + (2*L) * avg (fun x => ∑ i, (g i x)^2) := by
      rw [avg_add, avg_scale, avg_scale]
      rfl
    _ ≤ 2*(2:ℝ)^B + (2*L) * (Y.S.card * T) := add_le_add
      (mul_le_mul_of_nonneg_left hr (by norm_num)) (mul_le_mul_of_nonneg_left havg (by positivity))
    _ = _ := by unfold L; ring

namespace PromoteProof

/-- On the original slab, a large principal part forces the
residual to pay at least a unit of the normalized square penalty. -/
private theorem slab (q r : Cube ι → ℝ) (hD : 2 ≤ D)
    (hr : ms r ≤ (2:ℝ)^(2*D))
    (hs : err (D+1) ≤ prob (fun y => |q y + r y| ≤ 1)) :
    err (D+2) ≤ prob (fun y => |q y| ≤ (2:ℝ)^(4*D)) := by
  let T := (2:ℝ)^(2*D)
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht' : 0 < T := by unfold T; positivity
  have hm : 1 + T ≤ (2:ℝ)^(4*D) := by
    calc
      _ ≤ 2 * T := by linarith
      _ = (2:ℝ)^(2*D+1) := by rw [pow_succ']
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (T^2)⁻¹ * ms r ≤ err (D+2) := by
    calc
      _ ≤ (T^2)⁻¹ * T := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 1 / T := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc : prob (fun y => |q y + r y| ≤ 1) ≤
      prob (fun y => |q y| ≤ (2:ℝ)^(4*D)) + (T^2)⁻¹ * ms r := by
    unfold prob ms
    rw [← avg_scale, ← avg_add]
    apply avg_mono
    intro y
    have hu : 0 ≤ (T^2)⁻¹ * (r y)^2 := by positivity
    split
    next hy =>
      split
      · exact le_add_of_nonneg_right hu
      next hbig =>
        have hb : T ≤ |r y| := by
          have h := abs_sub (q y + r y) (r y)
          rw [add_sub_cancel_right] at h
          linarith
        rw [zero_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        exact sq_le_sq.mpr (by rw [abs_of_pos ht']; exact hb)
    next => split <;> positivity
  have hscale : err (D+1) = 2 * err (D+2) := by
    unfold err
    rw [show D+2 = D+1+1 by omega, pow_succ _ (D+1)]
    field_simp
  linarith only [hs,hscale,hc,he]

private theorem tail_mono (f : Cube ι → ℝ) (t : ℕ)
    (J K : Finset ι) (hjk : J ⊆ K) :
    ms (purePart t K f) ≤ tailMass t J f := by
  rw [purePart, ms_expansion, tailMass]
  apply sum_le_sum
  intro M _
  by_cases h : M.card = t ∧ Disjoint M K
  · rw [if_pos h, if_pos ⟨h.1,h.2.mono_right hjk⟩]
  · rw [if_neg h, zero_pow (by decide : 2 ≠ 0)]
    split <;> positivity

theorem poly_pure (f : Cube ι → ℝ) (t : ℕ) (K : Finset ι) :
    Poly t (purePart t K f) := by
  apply Poly.sum univ (fun S x =>
    (if S.card = t ∧ Disjoint S K then mom f S else 0) * chi S x)
  intro S _
  split
  next h => exact (Poly.term S h.1.le).scale _
  next => simpa only [zero_mul] using (Poly.zero (d := t) (ι := ι))

theorem row {b : ℕ} (ht : HeadAt t b) (hB : 1000 ≤ B) (hD : B+3 ≤ D)
    (f r : Cube ι → ℝ) (hf : Poly t f) (hr : ms r ≤ (2:ℝ)^(2*B))
    (hs : err (D+1) ≤ prob (fun y => |f y + r y| ≤ 1)) :
    ∃ J : Finset ι, J.card ≤ 2^(b*(D+2)) ∧ ∀ K, J ⊆ K →
      ms (purePart t K f) ≤ (2:ℝ)^(8*D + b*(D+2)) := by
  let M := (2:ℝ)^(4*D)
  have hm : 0 < M := by unfold M; positivity
  have he := slab f r (by omega : 2 ≤ D)
    (hr.trans (pow_le_pow_right₀ (by norm_num) (by omega))) hs
  have hp : err (D+2) ≤ prob (fun y => |M⁻¹ * f y| ≤ 1) := by
    simpa only [← div_eq_inv_mul, abs_div, abs_of_pos hm, div_le_iff₀ hm, one_mul] using he
  obtain ⟨J,hc,htail⟩ := ht ι _ (D+2) (by omega) (hf.scale M⁻¹) hp
  refine ⟨J,hc,fun K hjk => (tail_mono f t J K hjk).trans ?_⟩
  have hscale : tailMass t J f = M^2 * tailMass t J (fun y => M⁻¹ * f y) := by
    rw [tailMass, tailMass, mul_sum]
    apply sum_congr rfl
    intro S _
    rw [mom_scale]
    split
    · field_simp
    · rw [mul_zero]
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left htail (sq_nonneg M)).trans_eq ?_
  unfold M
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

end PromoteProof
end
end Chow.Deg
