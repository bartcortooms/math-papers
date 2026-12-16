import ExpectedCube
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! Walsh estimates for the counting measure on a finite Boolean cube.
Products add at most the two degrees, and the eigenvalue of a character
is the size of its support. Orthogonality then gives the quadratic bound. -/

namespace CubeBernstein
noncomputable section
open Finset ComplexConjugate
open scoped symmDiff

variable {I : Type}

private theorem sq_as_product (z : ℂ) : (‖z‖ : ℂ)^2 = conj z * z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem walsh_real (s : Finset I) (x : Point I) : conj (walsh s x) = walsh s x := by
  unfold walsh
  rw [map_prod]
  exact prod_congr rfl fun i _ => by cases x i <;> simp

private theorem walsh_change [DecidableEq I] (s : Finset I) (x : Point I) (i : I) :
    walsh s (change x i) = (if i ∈ s then (-1 : ℂ) else 1) * walsh s x := by
  unfold walsh
  rw [← prod_ite_eq s i (fun _ => (-1 : ℂ)), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i = j <;> cases hj : x j <;> simp [change, h, hj]

variable [Fintype I] [DecidableEq I]

theorem lap_sum (d : ℕ) (a : Finset I → ℂ) (x : Point I) :
    lap (fun y => ∑ s : Finset I with s.card ≤ d, a s * walsh s y) x =
      ∑ s : Finset I with s.card ≤ d, (s.card : ℂ) * (a s * walsh s x) := by
  simp only [lap, ← sum_sub_distrib, Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have diff (i : I) :
      (a s * walsh s x - a s * walsh s (change x i)) / 2 =
        if i ∈ s then a s * walsh s x else 0 := by
    rw [walsh_change]
    split <;> ring
  simp_rw [diff, ← sum_filter]
  simp [nsmul_eq_mul]

private def factor (s : Finset I) (i : I) (b : Bool) : ℂ :=
  if i ∈ s then (if b then -1 else 1) else 1

private theorem walsh_product (s : Finset I) (x : Point I) :
    walsh s x = ∏ i, factor s i (x i) := by
  unfold factor
  rw [← prod_filter]
  simp [walsh]

private theorem walsh_mul (s t : Finset I) (x : Point I) :
    walsh s x * walsh t x = walsh (s ∆ t) x := by
  rw [walsh_product, walsh_product, walsh_product, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> cases x i <;>
    simp [factor, mem_symmDiff, hs, ht]

private theorem walsh_mean (s : Finset I) (hs : s.Nonempty) :
    ∑ x : Point I, walsh s x = 0 := by
  simp only [walsh_product]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (factor s)]
  obtain ⟨i, hi⟩ := hs
  exact prod_eq_zero (mem_univ i) (by simp [factor, hi])

private theorem low_sum {J : Type} (A : Finset J) (g : J → Point I → ℂ) (d : ℕ)
    (h : ∀ j ∈ A, low d (g j)) : low d (fun x => ∑ j ∈ A, g j x) := by
  classical
  unfold low at h
  choose! a ha using h
  refine ⟨fun s => ∑ j ∈ A, a j s, fun x => ?_⟩
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => ha j hj x

private theorem low_mul {f g : Point I → ℂ} {d e : ℕ} (hf : low d f) (hg : low e g) :
    low (d+e) (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  simp only [ha, hb, sum_mul]
  simp only [mul_sum]
  apply low_sum
  intro s hs
  apply low_sum
  intro t ht
  have bound : (s ∆ t).card ≤ d + e :=
    (card_le_card symmDiff_subset_union).trans ((card_union_le _ _).trans
      (Nat.add_le_add (mem_filter.mp hs).2 (mem_filter.mp ht).2))
  refine ⟨fun u => if u = s ∆ t then a s * b t else 0, fun x => ?_⟩
  rw [sum_eq_single_of_mem (s ∆ t) (mem_filter.mpr ⟨mem_univ _, bound⟩)]
  · simp [← walsh_mul]
    ring
  · intro u _ hu
    simp only [if_neg hu, zero_mul]

private theorem low_conj {d : ℕ} {f : Point I → ℂ} (h : low d f) :
    low d (fun x => conj (f x)) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun s => conj (a s), fun x => ?_⟩
  simp only [ha, map_sum, map_mul, walsh_real]

theorem low_polar (r d : ℕ) (f : Point I → ℂ) (h : low d f) :
    low ((2*r+1)*d) (polarPower r f) := by
  induction r with
  | zero =>
    have base : polarPower 0 f = f := by funext x; simp [polarPower]
    simpa [base] using h
  | succ r ih =>
    have step : polarPower (r+1) f =
        fun x => (conj (f x) * f x) * polarPower r f x := by
      funext x
      simp only [polarPower, ← sq_as_product, Nat.mul_add, Nat.mul_one, pow_add]
      ring
    rw [step, show (2*(r+1)+1)*d = (d+d) + (2*r+1)*d by ring]
    exact low_mul (low_mul (low_conj h) h) ih

/- A real diagonal multiplier in Walsh coordinates. The factor |Point I|
comes from the unnormalised counting measure. -/
private theorem weighted (d : ℕ) (a : Finset I → ℂ) (b : Finset I → ℝ) :
    (∑ x : Point I, conj (∑ s : Finset I with s.card ≤ d, a s * walsh s x) *
      (∑ t : Finset I with t.card ≤ d, (b t : ℂ) * (a t * walsh t x))) =
    ((∑ s : Finset I with s.card ≤ d,
      b s * ((Fintype.card (Point I) : ℝ) * ‖a s‖^2) : ℝ) : ℂ) := by
  have inner (s t : Finset I) :
      (∑ x, conj (a s) * walsh s x * ((b t : ℂ) * (a t * walsh t x))) =
        conj (a s) * ((b t : ℂ) * a t) * (∑ x, walsh (s ∆ t) x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← walsh_mul]
    ring
  simp only [map_sum, map_mul, walsh_real, sum_mul]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem s hs]
  · rw [inner, (symmDiff_eq_empty.mpr rfl : s ∆ s = ∅)]
    simp only [walsh, prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, sq_as_product]
    ring
  · intro t _ ht
    rw [inner, walsh_mean _ (symmDiff_nonempty.mpr (Ne.symm ht)), mul_zero]

theorem quadratic (d : ℕ) (f : Point I → ℂ) (h : low d f) :
    ‖∑ x, conj (f x) * lap f x‖ ≤ (d : ℝ) * moment 2 f := by
  obtain ⟨a, ha⟩ := h
  have mass : moment 2 f = ∑ s : Finset I with s.card ≤ d,
      (Fintype.card (Point I) : ℝ) * ‖a s‖^2 := by
    apply Complex.ofReal_injective
    simpa only [moment, Complex.ofReal_sum, Complex.ofReal_pow, sq_as_product,
      Complex.ofReal_one, one_mul, ← ha] using weighted d a (fun _ => 1)
  have diag := weighted d a (fun s => s.card)
  have op (x : Point I) : lap f x =
      ∑ s : Finset I with s.card ≤ d, (s.card : ℂ) * (a s * walsh s x) := by
    rw [funext ha]
    exact lap_sum d a x
  simp only [Complex.ofReal_natCast, ← op, ← ha] at diag
  have hn (s : Finset I) : 0 ≤ (Fintype.card (Point I) : ℝ) * ‖a s‖^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hn' : 0 ≤ ∑ s : Finset I with s.card ≤ d,
      (s.card : ℝ) * ((Fintype.card (Point I) : ℝ) * ‖a s‖^2) :=
    sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hn s)
  rw [diag, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn', mass, mul_sum]
  exact sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp hs).2) (hn s)

#print axioms lap_sum
#print axioms low_polar
#print axioms quadratic

end
end CubeBernstein
