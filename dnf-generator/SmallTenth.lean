import ExpectedTenth
import DLSize

namespace SmallBias
open Finset
noncomputable section

private theorem numeric (s A t x y : ℝ) (hs : 0 ≤ s) (_ha : 0 ≤ A) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hts : (512*(1+s+2*A))*t = 1)
    (hx : 2*x ≤ 1/16) (hy : s*y ≤ 1/32) :
    2*(x+A*t) + s*(y+t^2) ≤ 1/10 := by
  have ht2 : t^2 ≤ t := by nlinarith
  linarith only [ht, hts, hx, hy, mul_le_mul_of_nonneg_left ht2 hs]

theorem tenth_of_generator (h : Generator) : Tenth := by
  intro K _ _ _ ψ ha hn n s vars val hK
  let w := DL.sizeWidth s
  let d := DL.sizeDegree w
  let D := 2*d+2*w
  let A := ((2*w+1:ℕ):ℝ) * 2^(3*D) * (2 * (128*(w:ℝ))^D)
  let t := 1 / scale s
  have hA : 0 ≤ A := by unfold A; positivity
  have eq : scale s = 512*(1+(s:ℝ)+2*A) := rfl
  have lb : 1 ≤ scale s := by rw [eq]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have pos : 0 < scale s := zero_lt_one.trans_le lb
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using lb)
  have he : 512*(1+(s:ℝ)+2*A)*t = 1 := by rw [← eq]; unfold t; field_simp
  have hw : 1 ≤ w := by unfold w DL.sizeWidth; omega
  obtain ⟨hd,hx⟩ := DL.sizeDegree_spec w hw
  have hsize : (n:ℝ)/Fintype.card K ≤ t^2 := by
    unfold t
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hK
  refine (h K ψ ha hn n s w d vars val t hw hd ht ht1 hsize).trans ?_
  have hnum := numeric s A t _ _ (by positivity) hA ht ht1 he hx (DL.sizeWidth_error s)
  have e : Err w d t = 2*(Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w)) + A*t) := by
    unfold Err A D
    ring
  rw [e]
  exact hnum

end
end SmallBias
