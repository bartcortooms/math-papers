import QEntry

/-! Recover conditional coefficients everywhere on the affine hull. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Joint

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : ℕ} {S : Finset (Cube ι)} {D : Cube ι → ℕ}
    {a : κ → Option ι → ℝ} {t : ℝ} (E : ↥S → Entry ι κ)

def den (i : ↥S) : ℝ := iaff (E i).A i
def alpha (i : ↥S) (x : Cube ι) : ℝ := (iaff (E i).A x : ℝ) / den E i

theorem interpolate (h : ∀ i, Good L D a t i (E i))
    (b : Option ι → ℝ) (x : Cube ι) (hx : hull S x) :
    aff b x = ∑ i : ↥S, alpha E i x * aff b i := by
  let c (j : Option ι) := b j - ∑ i : ↥S, (E i).A j * (aff b i / den E i)
  have he (z : Cube ι) : aff c z = aff b z - ∑ i : ↥S, alpha E i z * aff b i := by
    simp only [c, aff, sub_mul, sum_sub_distrib, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [alpha, real_aff, aff, div_mul_eq_mul_div]
    conv_rhs => rw [sum_mul, sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hzero (z : Cube ι) (hz : z ∈ S) : aff c z = 0 := by
    rw [he, Fintype.sum_eq_single (⟨z,hz⟩ : ↥S)]
    · have hden : den E ⟨z,hz⟩ ≠ 0 := by
        exact Int.cast_ne_zero.mpr (h ⟨z,hz⟩).nz
      change aff b z - den E ⟨z,hz⟩ / den E ⟨z,hz⟩ * aff b z = 0
      rw [div_self hden, one_mul, sub_self]
    · intro i hi
      have hz' : z ≠ i.val := fun h' => hi (Subtype.ext h'.symm)
      simp [alpha, (h i).zero z hz hz']
  exact sub_eq_zero.mp ((he x).symm.trans (hx c hzero))

theorem alpha_le (h : ∀ i, Good L D a t i (E i)) (i : ↥S) (x : Cube ι) :
    |alpha E i x| ≤ vecSize (E i).A := by
  have hd : 1 ≤ |den E i| := by
    unfold den
    exact_mod_cast Int.one_le_abs (h i).nz
  rw [alpha, abs_div]
  exact (div_le_self (abs_nonneg _) hd).trans (bound_aff _ _)

def residual (q : Cube κ → ℝ) (t : ℝ) (x : Cube ι) (y : Cube κ) : ℝ :=
  q y / t + ∑ i : ↥S, alpha E i x * lin (E i).r y

theorem paired_residual {q : Cube κ → ℝ} (hq : Poly q) (t : ℝ) :
    paired (residual E q t) := by
  apply plus
  · have h := scalar t⁻¹ (tail_poly (ι := ι) hq)
    simpa only [div_eq_inv_mul] using h
  · refine sum_poly (fun (i : ↥S) x y => alpha E i x * lin (E i).r y) ?_
    intro i
    have h := scalar (den E i)⁻¹ (bilinear (fun j => ((E i).A j:ℝ)) (E i).r)
    simpa only [alpha, div_eq_inv_mul, real_aff, mul_assoc] using h

theorem slope_sum (h : ∀ i, Good L D a t i (E i)) (x : Cube ι)
    (hx : hull S x) (y : Cube κ) :
    lin (fun j => aff (a j) x) y / t =
      ∑ i : ↥S, alpha E i x * (lin (E i).r y + ∑ l, (iline ((E i).k l) y:ℝ) * (E i).v l) := by
  have he (j : κ) : aff (a j) x / t = ∑ i : ↥S,
      alpha E i x * ((E i).r j + ∑ l, (E i).v l * ((E i).k l j:ℝ)) := by
    rw [interpolate E h _ x hx, sum_div]
    exact sum_congr rfl fun i _ => by rw [mul_div_assoc, (h i).split]
  rw [lin, sum_div]
  simp only [← div_mul_eq_mul_div, he, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum, add_mul, sum_add_distrib, lin, real_line]
  congr 2
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring

end Joint
end
end Chow.Q
