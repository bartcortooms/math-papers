import SmallBase
import DLSize

/-! Arbitrary-width DNFs for locally biased inputs. The shortening and
default-rule arguments are adapted from DLSize. For the new probability
bound, expand a cylinder into parity characters of its own support.
-/

namespace DL
noncomputable section
open Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {s w D : ℕ} {t u : ℝ}

namespace Wide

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

omit [Fintype α] [DecidableEq α] in
private theorem site (i : α) (a b : Bool) :
    2 * (if a = b then (1:ℝ) else 0) = 1 + xi (fair i) a * xi (fair i) b := by
  unfold xi fair
  rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt (by norm_num)]
  cases a <;> cases b <;> norm_num [bit]

omit [Fintype α] [DecidableEq α] in
private theorem cylinder (S : Finset α) (v x : Bits α) :
    2^S.card * matchCost S v x = ∑ T ∈ S.powerset, char fair T x * char fair T v := by
  calc
    _ = ∏ i ∈ S, (2 * (if x i = v i then 1 else 0) : ℝ) := by
      rw [prod_mul_distrib, prod_const]
      rfl
    _ = ∏ i ∈ S, (1 + xi (fair i) (x i) * xi (fair i) (v i)) :=
      prod_congr rfl fun i _ => site i (x i) (v i)
    _ = _ := by simp only [prod_one_add, prod_mul_distrib, char]

omit [Fintype α] [DecidableEq α] in
private theorem abs_char (T : Finset α) (v : Bits α) : |char fair T v| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, one_pow, sq, char, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold xi fair
  rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt (by norm_num)]
  cases v i <;> norm_num [bit]

private theorem matchCost_mean (P : Bits α → ℝ)
    (hm : ∑ x, P x = 1) (hp : biasAt P D t) (S : Finset α) (v : Bits α)
    (hS : S.card ≤ D) :
    (∑ x, P x * matchCost S v x) ≤ (1/2:ℝ)^S.card + t^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^S.card by positivity)
  have he (T : Finset α) :
      (∑ x, P x * (char fair T x * char fair T v)) =
        fc P fair (fun _ => 1) T * char fair T v := by
    simp only [fc, one_mul, sum_mul, mul_assoc]
  calc
    _ = ∑ T ∈ S.powerset, fc P fair (fun _ => 1) T * char fair T v := by
      rw [mul_sum]
      simp_rw [mul_left_comm ((2:ℝ)^S.card) (P _), cylinder, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun T _ => he T
    _ ≤ ∑ T ∈ S.powerset, ((if T = ∅ then (1:ℝ) else 0) + t^2) := by
      apply sum_le_sum
      intro T hT
      by_cases h : T = ∅
      · subst T
        simp only [fc, char, prod_empty, mul_one, hm, if_true]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [if_neg h, zero_add]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_char, mul_one]
        exact hp T (nonempty_iff_ne_empty.mpr h)
          ((card_le_card (mem_powerset.mp hT)).trans (by omega))
    _ = 2^S.card * ((1/2:ℝ)^S.card + t^2) := by
      rw [sum_add_distrib, mul_add, ← mul_pow]
      simp [card_powerset]

private theorem shorten_cost (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hm : ∑ x, P x = 1) (hp : biasAt P D t) (hk : w ≤ D)
    (vars small : Fin s → Finset α) (val : Fin s → Bits α)
    (hsub : ∀ j, small j ⊆ vars j)
    (hlen : ∀ j, small j = vars j ∨ (small j).card = w) :
    0 ≤ (∑ x, P x * dnf small val x) - ∑ x, P x * dnf vars val x ∧
    (∑ x, P x * dnf small val x) - (∑ x, P x * dnf vars val x) ≤ s * ((1/2:ℝ)^w + t^2) := by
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
    _ ≤ ∑ _j : Fin s, ((1/2:ℝ)^w + t^2) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      by_cases hj : (small j).card = w
      · simp only [cost, if_pos hj]
        simpa only [hj] using matchCost_mean P hm hp (small j) (val j) (hj.le.trans hk)
      · simp only [cost, if_neg hj, mul_zero, sum_const_zero]
        positivity
    _ = _ := by simp [mul_add]

end Wide
open Wide

/-- Extending an estimate for first rules to DNFs with unlimited widths
costs a single union bound, since shortening increases acceptance for both laws. -/
theorem wide_bias (vars : Fin s → Finset α) (val : Fin s → Bits α)
    (hw : w ≤ D) (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x) (hm : ∑ x, P x = 1)
    (hp : biasAt P D t)
    (main : ∀ (R : Rules α (s+1) w) (b : Fin (s+1) → ℝ), (∀ j, |b j| ≤ 1) →
      |(∑ x, P x * b (R.win x)) - ∑ x, law fair x * b (R.win x)| ≤ u) :
    |(∑ x, P x * dnf vars val x) - ∑ x, law fair x * dnf vars val x| ≤
      u + s * ((1/2:ℝ)^w + t^2) := by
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
  have hf : ∀ i : α, 0 < fair i ∧ fair i < 1 := by intro i; norm_num [fair]
  have hq : biasAt (law fair : Bits α → ℝ) D t := by
    intro S he hc
    rw [local_mean _ _ _ hf (law_local fair (2*D)) S hc he, abs_zero]
    exact sq_nonneg _
  have cmp := main R (fun j => if j.val < s then 1 else 0)
    (by intro j; by_cases h : j.val < s <;> norm_num [h])
  simp only [← hr] at cmp
  have left := shorten_cost P hn hm hp hw vars small val hsub hlen
  have right := shorten_cost (law fair) (law_nonneg fair hf)
    (local_total _ _ _ (law_local fair 0)) hq hw vars small val hsub hlen
  rw [abs_le] at cmp ⊢
  constructor <;> linarith only [cmp.1, cmp.2, left.1, left.2, right.1, right.2]

#print axioms wide_bias
end
end DL
