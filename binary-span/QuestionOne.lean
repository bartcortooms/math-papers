import Sunflowers

/-!
The uniform log(w/δ) form, including width one and δ arbitrarily close to one.
The threshold includes the requirement of two distinct terms.
-/
namespace SharpSpan
open Finset
open scoped Classical
noncomputable section

variable {α Y : Type} [DecidableEq α] [Fintype α] [Fintype Y]
variable {A : Finset (Finset α)} {q δ : ℝ} {w k : ℕ}

private def lit (B : α → Y → Bool) (t : Finset α) (y : Y) : ℝ :=
  if ∀ i ∈ t, B i y = true then 1 else 0

private theorem lit_mean (R : Y → ℝ) (B : α → Y → Bool) (law : LocalProduct R B q k)
    (t : Finset α) (ht : t.card ≤ k) :
    (∑ y, R y * lit B t y) = q^t.card := by
  let f := fun (_ : α) (b : Bool) => if b then (1:ℝ) else 0
  have he (y : Y) : lit B t y = ∏ i ∈ t, f i (B i y) := by
    unfold lit
    split
    next h => exact (prod_eq_one (fun i hi => by simp [f,h i hi])).symm
    next h =>
      push Not at h
      obtain ⟨i,hi,hb⟩ := h
      exact (prod_eq_zero hi (by simp [f,hb])).symm
  simp_rw [he]
  simpa [f] using law t ht f

omit [Fintype Y] in
private theorem lit_mul (B : α → Y → Bool) (t u : Finset α) (y : Y) :
    lit B t y * lit B u y = lit B (t ∪ u) y := by
  have h : (∀ i ∈ t ∪ u, B i y = true) ↔
      (∀ i ∈ t, B i y = true) ∧ (∀ i ∈ u, B i y = true) := by
    simp [or_imp,forall_and]
  unfold lit
  rw [if_congr h rfl rfl]
  by_cases a : ∀ i ∈ t, B i y = true
  · rw [if_pos a,one_mul,if_congr (and_iff_right a) rfl rfl]
  · rw [if_neg a,zero_mul,if_neg (fun ab => a ab.1)]

private theorem second (R : Y → ℝ) (B : α → Y → Bool) (law : LocalProduct R B q k)
    (hk : 2 ≤ k) (ones : ∀ t ∈ A, t.card = 1) :
    (∑ y, R y * (∑ t ∈ A, lit B t y)^2) ≤ A.card*q + (A.card*q)^2 := by
  have pairBound (t : Finset α) (ht : t ∈ A) (u : Finset α) (hu : u ∈ A) :
      (∑ y, R y * (lit B t y * lit B u y)) ≤ (if u = t then q else 0) + q^2 := by
    simp_rw [lit_mul]
    by_cases he : u = t
    · subst u
      rw [union_idempotent,lit_mean R B law t (by rw [ones t ht]; omega),ones t ht,pow_one,if_pos rfl]
      linarith [sq_nonneg q]
    · have htu : (t ∪ u).card = 2 := by
        obtain ⟨a,ha⟩ := card_eq_one.mp (ones t ht)
        obtain ⟨b,hb⟩ := card_eq_one.mp (ones u hu)
        subst t u
        have hne : a ≠ b := by intro h; exact he (by rw [h])
        simp [hne]
      rw [lit_mean R B law _ (htu.le.trans hk),htu,if_neg he,zero_add]
  calc
    _ = ∑ t ∈ A, ∑ u ∈ A, ∑ y, R y * (lit B t y * lit B u y) := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_comm]
    _ ≤ ∑ t ∈ A, ∑ u ∈ A, ((if u = t then q else 0) + q^2) :=
      sum_le_sum fun t ht => sum_le_sum fun u hu => pairBound t ht u hu
    _ = _ := by
      simp_rw [sum_add_distrib, sum_ite_eq']
      rw [sum_congr (s₂ := A) (g := fun _ => q) rfl (fun t ht => if_pos ht)]
      simp only [sum_const,nsmul_eq_mul]
      ring

private theorem one_bound (R : Y → ℝ) (B : α → Y → Bool) (hR : ∀ y, 0 ≤ R y)
    (hq : 0 < q) (law : LocalProduct R B q k)
    (hk : 2 ≤ k) (ones : ∀ t ∈ A, t.card = 1) (enough : 1 < δ*(1+A.card*q)) :
    (∑ y, if hit A B y then 0 else R y) < δ := by
  let Z := fun y => ∑ t ∈ A, lit B t y
  let m := (A.card:ℝ)*q
  have h0 : ∑ y, R y = 1 := by simpa using law ∅ (by simp) (fun _ _ => 1)
  have h1 : (∑ y, R y * Z y) = m := by
    unfold Z
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _t ∈ A, q := by
        apply sum_congr rfl
        intro t ht
        rw [lit_mean R B law t (by rw [ones t ht];omega),ones t ht,pow_one]
      _ = _ := by simp [m]
  have h2 : (∑ y, R y * Z y^2) ≤ m + m^2 := second R B law hk ones
  have hp : 0 < 1+m := by unfold m; positivity
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (1+m))
  calc
    _ ≤ ∑ y, R y * ((1+m) - Z y)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      by_cases h : hit A B y
      · rw [if_pos h,mul_zero]
        exact mul_nonneg (hR y) (sq_nonneg _)
      · have dead : Z y = 0 := by
          apply sum_eq_zero
          intro t ht
          exact if_neg (fun he => h ⟨t,ht,he⟩)
        rw [if_neg h,dead,sub_zero,mul_comm]
    _ = (1+m)^2 * (∑ y, R y) - 2*(1+m) * (∑ y, R y * Z y) +
          ∑ y, R y * Z y^2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ 1+m := by rw [h0,h1]; linarith
    _ < (1+m)^2 * δ := by
      change 1 < δ*(1+m) at enough
      linarith only [mul_lt_mul_of_pos_left enough hp]


omit [Fintype α] in
private theorem force_mono (R : Y → ℝ) (B : α → Y → Bool) (C : Finset α)
    (hR : ∀ y, 0 ≤ R y) :
    (∑ y, if hit A (forced C B) y then 0 else R y) ≤
    ∑ y, if hit A B y then 0 else R y := by
  apply sum_le_sum
  intro y _
  by_cases h : hit A B y
  · have hh : hit A (forced C B) y := by
      obtain ⟨t,ht,hty⟩ := h
      refine ⟨t,ht,fun i hi => ?_⟩
      unfold forced
      split
      · rfl
      · exact hty i hi
    rw [if_pos hh, if_pos h]
  · rw [if_neg h]
    split; exact hR y; exact le_rfl

/-- Uniform robust-sunflower bound with the logarithm in Question 1.
The cardinality hypotheses exclude a single-term DNF even as δ tends to one.
The actual intersection C is forced, leaving the law of the other bits alone. -/
theorem question_one (R : Y → ℝ) (B : α → Y → Bool) (hR : ∀ y, 0 ≤ R y)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hw : 1 ≤ w) (width : ∀ t ∈ A, t.card ≤ w) (two : 2 ≤ A.card)
    (large : ((12288/q)*logTwo (w/δ))^w < (A.card:ℝ))
    (indB : LocalProduct R B q (2 * (w + cutoff w δ))) :
    ∃ D ⊆ A, ∃ C : Finset α, 2 ≤ D.card ∧
      (∀ i, i ∈ C ↔ ∀ t ∈ D, i ∈ t) ∧
      (∑ y, if hit D (forced C B) y then 0 else R y) < δ := by
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases regime : 2 ≤ (w:ℝ)/δ
  · have hlog : 1 ≤ logTwo (w/δ) := by
      rw [logTwo, le_div_iff₀ lp,one_mul]
      exact Real.log_le_log (by norm_num) regime
    have hr : logTwo (4*w/δ) = 2 + logTwo (w/δ) := by
      unfold logTwo
      rw [mul_div_assoc,Real.log_mul (by norm_num) (by positivity),
        show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      push_cast
      field_simp
    have hs : requiredSpread w q δ ≤ 12288/q * logTwo (w/δ) := by
      rw [requiredSpread,hr]
      field_simp
      linarith
    have pos : 0 ≤ requiredSpread w q δ := by
      rw [requiredSpread,hr]
      exact mul_nonneg (by positivity) (by linarith)
    exact sunflower R B hR hq hq' hδ hδ' hw width
      ((pow_le_pow_left₀ pos hs w).trans_lt large) indB
  have small : (w:ℝ) < 2 * δ := (div_lt_iff₀ hδ).mp (lt_of_not_ge regime)
  have w1 : w = 1 := by
    have h : (w:ℝ) < 2 := by linarith
    have h' : w < 2 := by exact_mod_cast h
    omega
  subst w
  rw [Nat.cast_one, pow_one, div_mul_eq_mul_div, div_lt_iff₀ hq] at large
  let C := (univ : Finset α).filter (fun i => ∀ t ∈ A, i ∈ t)
  refine ⟨A,Subset.refl _,C,two,fun i => by simp [C],?_⟩
  apply lt_of_le_of_lt (force_mono R B C hR)
  by_cases h : ∅ ∈ A
  · have always (y : Y) : hit A B y := ⟨∅,h,by simp⟩
    simp [always,hδ]
  have ones : ∀ t ∈ A, t.card = 1 := by
    intro t ht
    have ne : t ≠ ∅ := by intro he; exact h (he ▸ ht)
    exact le_antisymm (width t ht) (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))
  have hl : 1-δ ≤ logTwo (1/δ) := by
    rw [logTwo,le_div_iff₀ lp,Real.log_div one_ne_zero hδ.ne', Real.log_one]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith [Real.log_le_sub_one_of_pos hδ]
  have hhalf : 1/2 < δ := by rw [Nat.cast_one] at small; linarith
  have hpos : 0 < (A.card:ℝ)*q := mul_pos
    (by exact_mod_cast (show 0 < A.card by omega)) hq
  have enough : 1 < δ*(1+A.card*q) := by
    linarith only [mul_lt_mul_of_pos_right hhalf hpos, large, hl, hδ']
  exact one_bound R B hR hq indB (by omega) ones enough

#print axioms question_one

end
end SharpSpan
