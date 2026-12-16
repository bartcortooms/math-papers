import ReviewMask

/-!
The actual polynomial at each shifted child. This uses exactly the sign
convention, Fourier normalization, and approximation predicate of Witness.
-/
namespace ReviewBridge
noncomputable section
open Finset Witness ReviewMask
variable {ι : Type}

theorem shift_twice (x v : Bits ι) : shift (shift x v) v = x := by
  funext i
  simp only [shift]
  cases x i <;> cases v i <;> rfl

theorem chi_shift (S : Finset ι) (x v : Bits ι) :
    chi S (shift x v) = chi S x * chi S v := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [shift]
  cases x i <;> cases v i <;> norm_num [sign]

variable [DecidableEq ι] [Fintype ι]

theorem hat_shift (f : Fn ι) (v : Bits ι) (S : Finset ι) :
    hat (fun x => f (shift x v)) S = hat f S * chi S v := by
  let e : Bits ι ≃ Bits ι :=
    ⟨fun x => shift x v, fun x => shift x v, fun x => shift_twice x v,
      fun x => shift_twice x v⟩
  unfold hat
  rw [← Equiv.sum_comp e (fun x => fair ι * f (shift x v) * chi S x), sum_mul]
  apply sum_congr rfl
  intro x _
  change fair ι * f (shift (shift x v) v) * chi S (shift x v) = _
  rw [shift_twice, chi_shift]
  ring

def trunc (W : ℕ) (f : Fn ι) : Fn ι :=
  walsh (fun S => if S.card ≤ W then hat f S else 0)

theorem low_trunc (W : ℕ) (f : Fn ι) : low (trunc W f) W := by
  intro S hs
  rw [trunc, hat_walsh, if_neg (not_le.mpr hs)]

theorem trunc_shift (f : Fn ι) (v : Bits ι) (W : ℕ) (x : Bits ι) :
    trunc W (fun y => f (shift y v)) x = trunc W f (shift x v) := by
  unfold trunc walsh
  apply sum_congr rfl
  intro S _
  simp only [hat_shift f v S, chi_shift]
  split <;> ring

/-- No invariance under the test law is presumed. -/
theorem approx_trunc (P f : Fn ι) (L W : ℕ)
    (h : ∀ v, (∑ x, P x *
      (trunc W (fun y => f (shift y v)) x - f (shift x v))^2) ≤
        Real.exp (-200 * (L:ℝ)) ^ 2) :
    Approx P f (trunc W f) L := by
  intro v
  simpa only [trunc_shift] using h v

/-- Symmetry of the two-law kernel used for the orientation swap. -/
def kernel (φ : ℕ → ℝ) (P f : Fn ι) : Fn ι := fun x =>
  ∑ S : Finset ι, φ S.card * (∑ y, P y * f y * chi S y) * chi S x

theorem kernel_symmetric (φ : ℕ → ℝ) (P Q f g : Fn ι) :
    ∑ x, P x * f x * kernel φ Q g x = ∑ y, Q y * g y * kernel φ P f y := by
  have aux (R T u v : Fn ι) :
      ∑ x, R x * u x * kernel φ T v x =
        ∑ S : Finset ι, φ S.card * (∑ y, T y * v y * chi S y) *
          (∑ x, R x * u x * chi S x) := by
    let coeff (S : Finset ι) := φ S.card * (∑ y, T y * v y * chi S y)
    change (∑ x, R x * u x * ∑ S, coeff S * chi S x) =
      ∑ S, coeff S * (∑ x, R x * u x * chi S x)
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    exact sum_congr rfl fun x _ => by ring
  rw [aux P Q f g, aux Q P g f]
  exact sum_congr rfl fun S _ => by ring

#print axioms low_trunc
#print axioms approx_trunc
#print axioms kernel_symmetric
end
end ReviewBridge
