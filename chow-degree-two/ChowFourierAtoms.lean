import ChowFourierBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The grid average counts every atom in a residue class. -/
namespace Chow.Fourier
noncomputable section
open Finset

variable {p d : ℕ}

abbrev Index (p d : ℕ) := Fin d → Fin p

def vec (a : Index p d) : Vec d := fun j => (a j).val

theorem vec_injective : Function.Injective (vec (p := p) (d := d)) := by
  intro a b h
  funext j
  apply Fin.ext
  exact_mod_cast (show ((a j).val : ℤ) = ((b j).val : ℤ) from congrFun h j)

private def char (u : ℝ) : ℂ := Complex.exp (u * Complex.I)

private theorem char_sum {α : Type} [Fintype α] (f : α → ℝ) :
    char (∑ i, f i) = ∏ i, char (f i) := by
  simp only [char, Complex.ofReal_sum, sum_mul, Complex.exp_sum]

private def axis (u : ℤ) (a : Fin p) : ℝ :=
  2 * Real.pi * ((u : ℝ) * ((a.val : ℝ) / (p : ℝ)))

private def angle (a : Index p d) (z : Vec d) : ℝ :=
  ∑ j, axis (z j) (a j)

private theorem axis_sum (hp : 0 < p) (u : ℤ) :
    ∃ r : ℝ, 0 ≤ r ∧ (∑ a : Fin p, char (axis u a)) = (r : ℂ) := by
  let t : ℝ := 2 * Real.pi * ((u : ℝ) / (p : ℝ))
  have root : char t ^ p = 1 := by
    rw [char, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I u]
    congr 1
    dsimp [t]
    push_cast
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have power (a : Fin p) : char (axis u a) = char t ^ a.val := by
    rw [char, char, ← Complex.exp_nat_mul]
    congr 1
    dsimp [axis, t]
    push_cast
    ring
  simp_rw [power]
  by_cases he : char t = 1
  · exact ⟨p, by positivity, by simp [he]⟩
  · refine ⟨0, le_rfl, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun j => char t ^ j), geom_sum_eq he, root]
    simp

private theorem alias_bound (hp : 0 < p) (z y : Vec d) :
    (@ite ℝ (z = y) (Classical.propDecidable _) 1 0) * (p : ℝ)^d ≤
      (∑ a : Index p d, char (angle a z - angle a y)).re := by
  by_cases h : z = y
  · subst z
    simp [char, Index]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [if_neg h, zero_mul]
  have split (a : Index p d) : char (angle a z - angle a y) =
      ∏ j, char (axis (z j - y j) (a j)) := by
    rw [angle, angle, ← sum_sub_distrib, char_sum]
    refine prod_congr rfl fun j _ => ?_
    congr 1
    simp only [axis, Int.cast_sub, sub_mul, mul_sub]
  choose r hr her using fun j => axis_sum hp (z j - y j)
  simp_rw [split]
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => Fin p)
    (fun j a => char (axis (z j - y j) a))]
  simp_rw [her]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact prod_nonneg fun j _ => hr j

private theorem char_bit (u : ℝ) :
    (∑ b : Bool, char (u * bit b)) = 2 * (Real.cos u : ℂ) := by
  rw [Fintype.sum_bool, Complex.ofReal_cos, Complex.cos]
  simp [bit, zi, char]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem angle_view (B : Matrix ι (Fin d) ℤ) (a : Index p d) (x : Cube ι) :
    angle a (view B x) = ∑ i, phase p B (vec a) i * bit (x i) := by
  simp only [angle, axis, view, Int.cast_sum, Int.cast_mul, phase, liftW, bit, vec,
    Int.cast_natCast, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem char_view (B : Matrix ι (Fin d) ℤ) (a : Index p d) :
    (∑ x : Cube ι, char (angle a (view B x))) =
      (Fintype.card (Cube ι) : ℂ) * (cf p B (vec a) : ℂ) := by
  simp_rw [angle_view, char_sum]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => char (phase p B (vec a) i * bit b))]
  simp_rw [char_bit]
  simp [prod_mul_distrib, cf, Complex.ofReal_prod, Cube]

private theorem char_bound (B : Matrix ι (Fin d) ℤ) (a : Index p d) (y : Vec d) :
    (∑ x : Cube ι, char (angle a (view B x) - angle a y)).re ≤
      (Fintype.card (Cube ι) : ℝ) * |cf p B (vec a)| := by
  have shift (u v : ℝ) : char (u - v) = char u * char (-v) := by
    rw [sub_eq_add_neg, char, char, char, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [shift]
  rw [← sum_mul, char_view]
  refine (Complex.re_le_norm _).trans ?_
  have hnorm (u : ℝ) : ‖char u‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  simp [hnorm]

theorem atom (hp : 0 < p) (B : Matrix ι (Fin d) ℤ) (y : Vec d) :
    prob (fun x => view B x = y) ≤
      (∑ a : Index p d, |cf p B (vec a)|) / (p : ℝ)^d := by
  unfold prob avg
  rw [div_le_div_iff₀ (by positivity) (by positivity), sum_mul]
  calc
    _ ≤ ∑ x : Cube ι, (∑ a : Index p d,
        char (angle a (view B x) - angle a y)).re :=
      sum_le_sum fun x _ => alias_bound hp (view B x) y
    _ = ∑ a : Index p d, (∑ x : Cube ι,
        char (angle a (view B x) - angle a y)).re := by
      simp only [Complex.re_sum]
      rw [sum_comm]
    _ ≤ (∑ a : Index p d, |cf p B (vec a)|) * (Fintype.card (Cube ι) : ℝ) := by
      rw [mul_comm _ (Fintype.card (Cube ι) : ℝ), mul_sum]
      exact sum_le_sum fun a _ => char_bound B a y

end
end Chow.Fourier
