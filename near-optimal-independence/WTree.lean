import WFourier

/-!
A shallow decision tree vanishes against the higher grid weights.
The query identity is valid at every real parameter, independently of
whether the product law is nonnegative.
-/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W k d : ℕ}

private theorem H_leaf {f : Fn ι} {x : Bits ι} {R : Finset ι}
    (h : ∀ y : Bits ι, (∀ j, j ∉ R → y j = x j) → f y = f x) (z : Bits ι) (t : ℝ) :
    H f x R z t = f x := by
  calc
    _ = ∑ v, law (mix R z t) v * f x := by
      apply sum_congr rfl
      intro v _
      by_cases good : ∀ j, j ∉ R → shift x v j = x j
      · rw [h _ good]
      obtain ⟨j, hj⟩ := not_forall.mp good
      obtain ⟨out, changed⟩ := Classical.not_imp.mp hj
      have bit : v j = false := by
        cases hv : v j
        · rfl
        · exact (changed (by simp [shift,hv])).elim
      have zero : law (mix R z t) v = 0 := by
        apply prod_eq_zero (mem_univ j)
        norm_num [bit, sign, mix, out]
      rw [zero, zero_mul, zero_mul]
    _ = f x := by rw [← sum_mul, law_total, one_mul]

/-- Index the sum by the actual input y rather than its displacement from x. -/
private theorem H_input (f : Fn ι) (x : Bits ι) (R : Finset ι) (z : Bits ι) (t : ℝ) :
    H f x R z t = ∑ y, law (mix R z t) (shift x y) * f y := by
  have inv : Function.Involutive (shift x) := by
    intro v
    funext j
    unfold shift
    cases x j <;> cases v j <;> rfl
  unfold H
  refine Fintype.sum_equiv ⟨shift x, shift x, inv, inv⟩ _ _ ?_
  intro v
  change _ = law (mix R z t) (shift x (shift x v)) * f (shift x v)
  rw [inv v]

private def branch (a b c : Bool) (t : ℝ) := (1 + sign (a == b) * (t + sign c / 2)) / 2

/-- Fixing the root bit makes the child mass zero away from its branch.
On that branch only the queried coordinate changes the mass. -/
private theorem branch_law {R : Finset ι} (i : ι) (hi : i ∈ R) (x z y : Bits ι)
    (b : Bool) (t : ℝ) :
    branch (x i) b (z i) t *
        law (mix (R.erase i) z t) (shift (setBit x i b) y) =
      if b = y i then law (mix R z t) (shift x y) else 0 := by
  let p := fun j => (1 + sign (shift x y j) * mix R z t j) / 2
  let q := fun j => (1 + sign (shift (setBit x i b) y j) * mix (R.erase i) z t j) / 2
  change branch (x i) b (z i) t * (∏ j, q j) = if b = y i then ∏ j, p j else 0
  have rest : (∏ j ∈ univ.erase i, q j) = ∏ j ∈ univ.erase i, p j := by
    apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [q, p, shift, setBit, ne, mix]
  have here : q i = if b = y i then 1 else 0 := by
    cases b <;> cases hy : y i <;> norm_num [q, shift, setBit, mix, sign, hy]
  rw [← mul_prod_erase _ q (mem_univ i), here, rest, ← mul_prod_erase _ p (mem_univ i)]
  split
  next e =>
    subst b
    simp [branch, p, shift, mix, hi]
  next => simp

private theorem H_query {R : Finset ι} (i : ι) (hi : i ∈ R) (f : Fn ι) (x z : Bits ι)
    (t : ℝ) :
    H f x R z t = ∑ b, branch (x i) b (z i) t * H f (setBit x i b) (R.erase i) z t := by
  simp_rw [H_input, mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [← mul_assoc, branch_law i hi]
  rw [← sum_mul]
  simp

/-- Keep the extra power j in the induction. An affine branch factor
uses only the child sums at j and j+1. -/
private theorem H_vanish (van : GridVanish) (G : Grid W) (hk : k ≤ W)
    {f : Fn ι} {x : Bits ι} {R : Finset ι} (h : Easy f x R d) (z : Bits ι) :
    ∀ j : ℕ, j+d < k →
      (∑ s, G.wt k s * (G.node s)^j * H f x R z (G.node s)) = 0 := by
  induction h with
  | @leaf x R d h =>
    intro j hj
    simp_rw [H_leaf h]
    rw [← sum_mul, van G hk (by omega : j < k), zero_mul]
  | @query x R d i hi _ ih =>
    intro j hj
    simp_rw [H_query i hi, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    let a := branch (x i) b (z i) 0
    let c := sign (x i == b) / 2
    have affine (w t u : ℝ) :
        w*t^j * (branch (x i) b (z i) t * u) =
          a * (w*t^j*u) + c * (w*t^(j+1)*u) := by
      unfold a c branch
      rw [pow_succ]
      ring
    simp_rw [affine]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih b j (by omega), ih b (j+1) (by omega)]
    simp

theorem part_zero (van : GridVanish) (G : Grid W) (hk : k ≤ W) {f : Fn ι}
    {x : Bits ι} {R : Finset ι} (h : Easy f x R d) (hd : d < k) (z : Bits ι) :
    part G k f x R z = 0 := by
  have test := H_vanish van G hk h z 0 (by omega)
  simp only [pow_zero, mul_one, H, mul_sum, ← mul_assoc] at test
  simp only [part, ker, sum_mul]
  rw [sum_comm]
  exact test

#print axioms part_zero

end
end Witness
