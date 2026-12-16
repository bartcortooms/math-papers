import UBoolTarget
import UTensorIdentity
import DPoly
import HierarchyBessel

/-! Rounding upward using coins that have no low-degree correlation.
The extra coordinates may be numerous. The target ignores them. -/
namespace Hierarchy
noncomputable section
open Finset Switch
namespace Rounding

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem bessel (R : Cube ι → ℝ) :
    (∑ S : Finset ι, (moment R S)^2) ≤ avg (fun x => (R x)^2) := by
  let a := Chow.Deg.mom R
  let T := Chow.Deg.expansion a
  have hp : avg (fun x => R x * T x) = ∑ S, (a S)^2 := by
    simpa only [a,sq] using Chow.Deg.expansion_pair a R
  have hs : avg (fun x => (T x)^2) = ∑ S, (a S)^2 := Chow.Deg.ms_expansion a
  have h : 0 ≤ avg (fun x => (R x)^2) - 2*avg (fun x => R x*T x) + avg (fun x => (T x)^2) := by
    rw [avg, avg, avg, ← mul_div_assoc, ← sub_div, ← add_div, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine div_nonneg (sum_nonneg fun x _ => ?_) (Nat.cast_nonneg _)
    linarith only [sq_nonneg (R x - T x)]
  rw [hp,hs] at h
  have he : a = moment R := by
    funext S
    simp only [a, Chow.Deg.mom, Chow.Deg.chi_hierarchy, moment]
    rfl
  rw [he] at h
  linarith only [h]

private theorem small {d : ℕ} (D R : Cube ι → ℝ) {a : ℝ} (h : ∀ x, |R x| ≤ a)
    (he : ∀ S : Finset ι, S.card ≤ d → moment D S = moment R S) :
    chowSq d D ≤ a^2 := by
  calc
    _ ≤ ∑ S, (moment R S)^2 := by
      refine sum_le_sum fun S _ => ?_
      split
      · rename_i hs
        rw [he S hs]
      · exact sq_nonneg _
    _ ≤ _ := bessel R
    _ ≤ _ := by
      rw [avg, div_le_iff₀' (by positivity)]
      calc
        _ ≤ ∑ _x : Cube ι, a^2 := by
          refine sum_le_sum fun x _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private theorem moment_cond (f : Cube ι → ℝ) (U : Cube ι → Cube κ → ℝ)
    (A : Finset ι) (B : Finset κ) :
    moment (fun z : Cube (ι ⊕ κ) => f (z ∘ Sum.inl) * U (z ∘ Sum.inl) (z ∘ Sum.inr))
      (A.disjSum B) = moment (fun x => f x * moment (U x) B) A := by
  conv_lhs =>
    rw [moment, chi_join, ← show
      (fun z : Cube (ι ⊕ κ) => (f (z ∘ Sum.inl) * chi A (z ∘ Sum.inl)) *
           (U (z ∘ Sum.inl) (z ∘ Sum.inr) * chi B (z ∘ Sum.inr))) =
      (fun z => f (z ∘ Sum.inl) * U (z ∘ Sum.inl) (z ∘ Sum.inr) *
           join (chi A) (chi B) z) from by funext z; unfold join; ring,
      avg_pair (fun x y => (f x * chi A x) * (U x y * chi B y))]
  rw [moment]
  apply congrArg avg
  funext x
  simp only [moment, avg, ← mul_sum, mul_div_assoc]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem oriented {p D : Cube ι → ℝ} {b : ℝ}
    (h : ∀ x, |D x| ≤ b ∧ (D x ≠ 0 → 0 < p x * D x)) (x : Cube ι) :
    |label p x| = 1 ∧ D x = label p x * |D x| := by
  by_cases hz : D x = 0
  · simp [hz, label]
    split <;> norm_num
  have hh := (h x).2 hz
  unfold label
  split
  · rename_i hn
    have hu : D x < 0 := lt_of_not_ge fun hd =>
      (not_le_of_gt hh) (mul_nonpos_of_nonpos_of_nonneg hn.le hd)
    simp [abs_of_neg hu]
  · rename_i hn
    have hu : 0 < D x := lt_of_not_ge fun hd =>
      (not_le_of_gt hh) (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hn) hd)
    simp [abs_of_pos hu]


/-- A guard that works throughout the range of the discrepancy suffices.
There is no dyadic restriction on the requested lower bound on mass. -/
theorem round_at {d N : ℕ} (b : ℝ) {μ : ℝ} {p D R : Cube ι → ℝ}
    (hp : Homogeneous d p) (ha : ∀ x, |D x| ≤ b ∧ (D x ≠ 0 → 0 < p x * D x))
    (hr : ∀ S : Finset ι, S.card ≤ d → moment D S = moment R S)
    (hmass : μ ≤ avg (fun x => |D x|)) (hsmall : ∀ x, |R x| ≤ eps N / 2)
    (F : ℝ → Cube κ → ℝ)
    (hF : ∀ z : ℝ, 0 ≤ z → z ≤ b →
      (∀ y, F z y = 0 ∨ F z y = 2) ∧ z ≤ avg (F z) ∧ avg (F z) ≤ z + eps N / 2 ∧
      ∀ S : Finset κ, S.Nonempty → S.card ≤ d → moment (F z) S = 0) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (P g : Cube α → ℝ),
      Homogeneous d P ∧ (∀ x, |g x| = 1) ∧
      let Z := fun x => label P x - g x
      μ ≤ avg (fun x => |Z x|) ∧ chowSq d Z ≤ (eps N)^2 := by
  let f := label p
  let U (x : Cube ι) := F |D x|
  have hf (x) : |f x| = 1 := (oriented ha x).1
  have hh (x : Cube ι) := hF |D x| (abs_nonneg _) (ha x).1
  let G (x : Cube ι) := f x * avg (U x)
  let W (z : Cube (ι ⊕ κ)) := f (z ∘ Sum.inl) * U (z ∘ Sum.inl) (z ∘ Sum.inr)
  let P := join p (fun _ : Cube κ => 1)
  have he (z : Cube (ι ⊕ κ)) : label P z = f (z ∘ Sum.inl) := by
    simp [label, f, P, join]
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, P, fun z => label P z - W z,
    homogeneous_join hp (one_homogeneous κ), ?_, ?_⟩
  · intro z
    change |label P z - W z| = 1
    rw [he]
    unfold W
    rcases (hh (z ∘ Sum.inl)).1 (z ∘ Sum.inr) with h | h
    · simp [U,h,hf]
    · rw [show f (z ∘ Sum.inl) - f (z ∘ Sum.inl)*U (z ∘ Sum.inl) (z ∘ Sum.inr) =
        -(f (z ∘ Sum.inl)) by unfold U; rw [h]; ring, abs_neg,hf]
  simp only [sub_sub_cancel]
  constructor
  · have h₁ : (fun z => |W z|) =
        fun z => U (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext z
      rw [show W z = _ from rfl, abs_mul, hf, one_mul]
      rcases (hh (z ∘ Sum.inl)).1 (z ∘ Sum.inr) with h | h <;> norm_num [U,h]
    rw [h₁, avg_pair U]
    refine le_trans hmass (div_le_div_of_nonneg_right ?_ (by positivity))
    exact sum_le_sum fun x _ => (hh x).2.1
  · let E (x : Cube ι) := R x + (G x - D x)
    have hE (x) : |E x| ≤ eps N := by
      have ha' : |G x - D x| ≤ eps N/2 := by
        change |f x * avg (U x) - D x| ≤ eps N/2
        conv_lhs => arg 1; rhs; rw [(oriented ha x).2]
        change abs (f x * avg (U x) - f x * |D x|) ≤ eps N/2
        rw [← mul_sub, abs_mul, hf, one_mul, abs_of_nonneg (sub_nonneg.mpr (hh x).2.1)]
        exact sub_le_iff_le_add'.mpr (hh x).2.2.1
      refine (abs_add_le _ _).trans ?_
      linarith only [hsmall x, ha']
    refine small W (join E (fun _ : Cube κ => 1)) (a := eps N) (fun z => ?_) ?_
    · simpa only [join, mul_one] using hE (z ∘ Sum.inl)
    intro S h
    obtain ⟨A,B,rfl⟩ := TensorProof.split_set S
    rw [card_disjSum] at h
    unfold W
    rw [moment_join, moment_cond f U]
    rcases B.eq_empty_or_nonempty with hb | hb
    · subst B
      simp only [moment_nil, avg_const, mul_one]
      change moment G A = moment E A
      unfold E
      rw [moment_add, moment_sub, hr A (by omega)]
      ring
    · have hF0 (x) : moment (U x) B = 0 := (hh x).2.2.2 B hb (by omega)
      have h0 : moment (fun _ : Cube κ => 1) B = 0 := by
        simpa [chi, hb.ne_empty.symm] using orthogonal (∅ : Finset κ) B
      simp only [hF0, h0, mul_zero]
      simp [moment,avg]

end Rounding

theorem boolean_conclude : Coins → BooleanConclude := by
  intro coins d L N hw
  obtain ⟨ι, _, _, p, D, R, hp, ha, hr, hmass, hsmall⟩ := hw
  obtain ⟨κ, _, _, F, hF⟩ := coins d N
  exact Rounding.round_at 1 hp ha hr.2 hmass hsmall F hF

#print axioms Hierarchy.boolean_conclude
end
end Hierarchy

