import DLBase
import DLGram
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean

/-! From the first-rule estimate to fair-input DNFs of arbitrary width.
Shortening a conjunction can only increase acceptance, so the two changes
of measure together cost at most one union bound over the wide terms. -/

namespace DL
noncomputable section
open Finset
open scoped Classical

/-- The first-rule theorem, exposed as a hypothesis for the reduction. -/
def FirstRule (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ {m w : ℕ} (R : Rules α m w) (_hw : 1 ≤ w) (d : ℕ)
    (_hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (P : Bits α → ℝ) (p : α → ℝ)
    (_hp : ∀ i, 0 < p i ∧ p i < 1) (_hn : ∀ x, 0 ≤ P x)
    (_hP : Local P p (4*d+4*w)) (b : Fin m → ℝ) (_hb : ∀ j, |b j| ≤ 1),
    |(∑ x, P x * b (R.win x)) - ∑ x, law p x * b (R.win x)| ≤
      2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w)))

variable {α : Type} [Fintype α] [DecidableEq α] {s w d : ℕ}

/-- Each rule tests all its specified literals. The empty disjunction is false. -/
def dnf (vars : Fin s → Finset α) (val : Fin s → Bits α) (x : Bits α) : ℝ :=
  if ∃ j, ∀ i ∈ vars j, x i = val j i then 1 else 0

private theorem dnf_rules (vars : Fin s → Finset α) (val : Fin s → Bits α)
    (width : ∀ j, (vars j).card ≤ w) :
    ∃ R : Rules α (s+1) w, ∀ x,
      dnf vars val x = if (R.win x).val < s then 1 else 0 := by
  let V (j : Fin (s+1)) : Finset α := if hj : j.val < s then vars ⟨j.val, hj⟩ else ∅
  let U (j : Fin (s+1)) : Bits α :=
    if hj : j.val < s then val ⟨j.val, hj⟩ else fun _ => false
  let choices (x : Bits α) :=
    univ.filter (fun j : Fin (s+1) => ∀ i ∈ V j, x i = U j i)
  have ne (x : Bits α) : (choices x).Nonempty :=
    ⟨Fin.last s, by simp [choices, V]⟩
  let win (x : Bits α) := (choices x).min' (ne x)
  have hit (x : Bits α) : ∀ i ∈ V (win x), x i = U (win x) i :=
    (mem_filter.mp (min'_mem _ (ne x))).2
  have first (x : Bits α) (j : Fin (s+1)) (h : ∀ i ∈ V j, x i = U j i) :
      win x ≤ j := min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)
  have width' (j : Fin (s+1)) : (V j).card ≤ w := by
    unfold V
    split
    · exact width _
    · simp
  refine ⟨⟨V, U, width', win, hit, first⟩, ?_⟩
  intro x
  have iff_win : (∃ j, ∀ i ∈ vars j, x i = val j i) ↔ (win x).val < s := by
    constructor
    · rintro ⟨j,hj⟩
      have h := first x j.castSucc (by simpa [V, U, j.isLt] using hj)
      exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h) j.isLt
    · intro h
      exact ⟨⟨_,h⟩, by simpa [V, U, h] using hit x⟩
  rw [dnf, if_congr iff_win rfl rfl]

private def matchCost (S : Finset α) (v x : Bits α) : ℝ :=
  ∏ i ∈ S, if x i = v i then (1:ℝ) else 0

omit [Fintype α] [DecidableEq α] in
private theorem matchCost_nonneg (S : Finset α) (v x : Bits α) :
    0 ≤ matchCost S v x :=
  prod_nonneg (fun _ _ => by split <;> norm_num)

private theorem matchCost_mean {k : ℕ} (P : Bits α → ℝ)
    (hP : Local P (fun _ => 1/2) k) (S : Finset α) (v : Bits α)
    (hS : S.card ≤ k) :
    (∑ x, P x * matchCost S v x) = (1/2:ℝ)^S.card := by
  unfold matchCost
  rw [hP S hS (fun i b => if b = v i then 1 else 0)]
  calc
    _ = ∏ _i ∈ S, (1/2:ℝ) := by
      apply prod_congr rfl
      intro i _
      cases v i <;> norm_num
    _ = _ := by simp

private theorem shorten_cost {k : ℕ} (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hP : Local P (fun _ => 1/2) k) (hk : w ≤ k)
    (vars small : Fin s → Finset α) (val : Fin s → Bits α)
    (hsub : ∀ j, small j ⊆ vars j)
    (hlen : ∀ j, small j = vars j ∨ (small j).card = w) :
    0 ≤ (∑ x, P x * dnf small val x) - ∑ x, P x * dnf vars val x ∧
    (∑ x, P x * dnf small val x) - (∑ x, P x * dnf vars val x) ≤ s * (1/2:ℝ)^w := by
  let cost (j : Fin s) (x : Bits α) :=
    if (small j).card = w then matchCost (small j) (val j) x else 0
  have cn (j : Fin s) (x : Bits α) : 0 ≤ cost j x := by
    unfold cost
    split
    · exact matchCost_nonneg _ _ _
    · exact le_rfl
  have point (x : Bits α) :
      0 ≤ dnf small val x - dnf vars val x ∧
        dnf small val x - dnf vars val x ≤ ∑ j, cost j x := by
    have nonneg := sum_nonneg (s := univ) (fun j _ => cn j x)
    by_cases h : ∃ j, ∀ i ∈ vars j, x i = val j i
    · obtain ⟨j,hj⟩ := h
      have h' : ∃ j, ∀ i ∈ small j, x i = val j i :=
        ⟨j, fun i hi => hj i (hsub j hi)⟩
      simpa [dnf, h', show ∃ j, ∀ i ∈ vars j, x i = val j i from ⟨j,hj⟩] using nonneg
    by_cases h' : ∃ j, ∀ i ∈ small j, x i = val j i
    · simp only [dnf, if_pos h', if_neg h, sub_zero]
      obtain ⟨j,hj⟩ := h'
      have len : (small j).card = w := (hlen j).resolve_left fun he =>
        h ⟨j, he ▸ hj⟩
      have one : cost j x = 1 := by
        rw [show cost j x = matchCost (small j) (val j) x from if_pos len]
        exact prod_eq_one fun i hi => if_pos (hj i hi)
      exact ⟨zero_le_one, one ▸ single_le_sum (fun l _ => cn l x) (mem_univ j)⟩
    simpa [dnf, h', h] using nonneg
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (hn x) (point x).1), ?_⟩
  calc
    _ ≤ ∑ x, P x * ∑ j, cost j x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x).2 (hn x)
    _ ≤ ∑ _j : Fin s, (1/2:ℝ)^w := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      by_cases hj : (small j).card = w
      · simp only [cost, if_pos hj]
        rw [matchCost_mean P hP _ _ (hj.le.trans hk), hj]
      · simp only [cost, if_neg hj, mul_zero, sum_const_zero]
        positivity
    _ = _ := by simp

/-- A finite size bound for arbitrary signed DNFs, with no width assumption. -/
theorem dnf_size_bound (main : FirstRule α)
    (vars : Fin s → Finset α) (val : Fin s → Bits α)
    (hw : 1 ≤ w) (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d)
    (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hP : Local P (fun _ => 1/2) (4*d+4*w)) :
    |(∑ x, P x * dnf vars val x) - ∑ x, law (fun _ => 1/2) x * dnf vars val x| ≤
      2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))) + s * (1/2:ℝ)^w := by
  have ex (j : Fin s) : ∃ S : Finset α,
      S ⊆ vars j ∧ S.card ≤ w ∧ (S = vars j ∨ S.card = w) := by
    by_cases hj : (vars j).card ≤ w
    · exact ⟨vars j, Subset.rfl, hj, Or.inl rfl⟩
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (le_of_not_ge hj)
    exact ⟨S,hS,hc.le,Or.inr hc⟩
  let small (j : Fin s) := (ex j).choose
  have hsub (j : Fin s) : small j ⊆ vars j := (ex j).choose_spec.1
  have width (j : Fin s) : (small j).card ≤ w := (ex j).choose_spec.2.1
  have hlen (j : Fin s) : small j = vars j ∨ (small j).card = w := (ex j).choose_spec.2.2
  obtain ⟨R,hr⟩ := dnf_rules small val width
  let fair := fun _ : α => (1:ℝ)/2
  have hp : ∀ i, 0 < fair i ∧ fair i < 1 := by intros; norm_num [fair]
  have cmp := main R hw d hd P fair hp hn hP (fun j => if j.val < s then 1 else 0)
    (by intro j; by_cases h : j.val < s <;> norm_num [h])
  simp only [← hr] at cmp
  have left := shorten_cost P hn hP (by omega : w ≤ 4*d+4*w) vars small val hsub hlen
  have right := shorten_cost (law fair) (law_nonneg fair hp) (law_local fair w)
    le_rfl vars small val hsub hlen
  change |(∑ x, P x * dnf vars val x) - ∑ x, law fair x * dnf vars val x| ≤ _
  rw [abs_le] at cmp ⊢
  constructor <;> linarith only [cmp.1, cmp.2, left.1, left.2, right.1, right.2]

/-- A direct logarithmic bound for the harmonic sum in the cutoff theorem. -/
theorem harm_le_one_add_log (n : ℕ) (hn : 1 ≤ n) : harm n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [harm]
  | succ n hn ih =>
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have step := Real.one_sub_inv_le_log_of_pos
      (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [Real.log_div (by positivity) np.ne', inv_div] at step
    have aux : 1 - (n:ℝ)/(n+1) = 1/(n+1:ℝ) := by
      field_simp
      ring
    rw [aux] at step
    rw [harm, sum_range_succ, Nat.cast_succ]
    unfold harm at ih
    linarith only [ih, step]

/-- With this width the additional truncation error is at most 1/32. -/
def sizeWidth (s : ℕ) : ℕ := Nat.log 2 s + 6

/-- A degree choice involving only the width and a logarithm. -/
def sizeDegree (w : ℕ) : ℕ :=
  ⌈(400:ℝ) * w * (1 + Real.log (2 * (w:ℝ)))^2 + 65536*w⌉₊

/-- A sufficient order of independence for error 1/8, at every size. -/
def sizeOrder (s : ℕ) : ℕ := 4 * sizeDegree (sizeWidth s) + 4 * sizeWidth s

theorem sizeWidth_error (s : ℕ) : (s:ℝ) * (1/2:ℝ)^sizeWidth s ≤ 1/32 := by
  have lt : (s:ℝ) < 2 ^ (Nat.log 2 s + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
    (by norm_num : (0:ℝ) < 32)]
  rw [sizeWidth, show Nat.log 2 s + 6 = (Nat.log 2 s + 1) + 5 by omega, pow_add]
  linarith only [lt]

theorem sizeDegree_spec (w : ℕ) (hw : 1 ≤ w) :
    (400:ℝ)*w*(harm (2*w))^2 ≤ sizeDegree w ∧
    2 * (Real.sqrt 2 * Real.exp (-(sizeDegree w:ℝ)/(1024*w))) ≤ 1/16 := by
  have wp : 0 < (w:ℝ) := by exact_mod_cast hw
  have lower : (400:ℝ) * w * (1 + Real.log (2 * (w:ℝ)))^2 + 65536*w ≤ sizeDegree w :=
    Nat.le_ceil _
  constructor
  · have hb := harm_le_one_add_log (2*w) (by omega)
    push_cast at hb
    have hn : 0 ≤ harm (2*w) := sum_nonneg (fun _ _ => by positivity)
    have hsq := pow_le_pow_left₀ hn hb 2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 400*w)).trans
      ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 65536*w)).trans lower)
  · have lb : (65536:ℝ)*w ≤ sizeDegree w :=
      (le_add_of_nonneg_left (by positivity)).trans lower
    have ratio : (64:ℝ) ≤ (sizeDegree w:ℝ)/(1024*w) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [lb]
    have ge : (64:ℝ) ≤ Real.exp ((sizeDegree w:ℝ)/(1024*w)) :=
      ratio.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have hexp : Real.exp (-(sizeDegree w:ℝ)/(1024*w)) ≤ 1/64 := by
      rw [neg_div, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) ge
    have sqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    calc
      _ ≤ 2 * (2 * (1/64:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul sqrt hexp (by positivity) (by norm_num))
          (by norm_num)
      _ = _ := by norm_num

/-- Constant error for any s-term DNF on unbiased bits, using only
the explicit order derived from the number of rules. -/
theorem dnf_constant_error (main : FirstRule α)
    (vars : Fin s → Finset α) (val : Fin s → Bits α)
    (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hP : Local P (fun _ => 1/2) (sizeOrder s)) :
    |(∑ x, P x * dnf vars val x) - ∑ x, law (fun _ => 1/2) x * dnf vars val x|
      ≤ 1/8 := by
  have hw : 1 ≤ sizeWidth s := by unfold sizeWidth; omega
  obtain ⟨hd,herr⟩ := sizeDegree_spec _ hw
  exact (dnf_size_bound main vars val hw hd P hn hP).trans
    ((add_le_add herr (sizeWidth_error s)).trans (by norm_num))

end
end DL
