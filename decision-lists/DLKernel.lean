import DLExpand
import Mathlib.Tactic.LinearCombination
import DLGram

/-! The two-witness kernel transports arbitrary bounded labels of the winning rule.
The kernel itself need not be nonnegative. -/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def atom (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (φ : ℕ → ℝ) (S : Finset α) : ℝ :=
  ∑ x, ∑ y, P x * Q y * b x * c y *
      (φ (S \ (T x ∪ T y)).card * char p S x * char p S y)

def mark (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (φ : ℕ → ℝ) (h : ℕ) (S : Finset α) : ℝ :=
  ∑ A : Finset α, ∑ B : Finset α, if A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = h then
    (-1:ℝ)^(A ∩ B).card * diff φ h S.card *
      fc P p (masked T b A) S * fc Q p (masked T c B) S else 0

private theorem xi_opp (q : ℝ) (hq : 0 < q ∧ q < 1) (a b : Bool) (hne : a ≠ b) :
    xi q a * xi q b = -1 := by
  have h : 0 < q*(1-q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  unfold xi
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt h.le, div_eq_iff h.ne']
  cases a <;> cases b <;> simp_all only [ne_eq, not_true_eq_false, bit, Bool.false_eq_true,
    ↓reduceIte] <;> ring

private theorem kill (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (x y : Bits α) (W : Finset α) (φ : ℕ → ℝ)
    (i : α) (hi : i ∈ W) (hne : x i ≠ y i) :
    (∑ S : Finset α, φ (S \ W).card * char p S x * char p S y) = 0 := by
  let f := fun S : Finset α => φ (S \ W).card * char p S x * char p S y
  have he : (∑ S : Finset α, f S) = ∑ S ∈ (insert i (univ.erase i)).powerset, f S := by
    rw [insert_erase (mem_univ i), powerset_univ]
  change (∑ S : Finset α, f S) = 0
  rw [he, sum_powerset_insert (notMem_erase i univ), ← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have his := notMem_mono (mem_powerset.mp hS) (notMem_erase i univ)
  have heq : insert i S \ W = S \ W := by
    ext j
    by_cases hj : j = i <;> simp [hj, hi]
  dsimp only [f, char]
  rw [heq, prod_insert his, prod_insert his]
  linear_combination (φ (S \ W).card * (∏ j ∈ S, xi (p j) (x j)) *
    (∏ j ∈ S, xi (p j) (y j))) * (xi_opp (p i) (hp i) (x i) (y i) hne)

theorem transport {m w : ℕ} (R : Rules α m w) (P Q : Bits α → ℝ)
    (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (b : Fin m → ℝ) (φ : ℕ → ℝ) :
    (∑ S, atom P Q p (fun x => R.vars (R.win x)) (fun x => b (R.win x)) (fun _ => 1) φ S) =
      ∑ S, atom P Q p (fun x => R.vars (R.win x)) (fun _ => 1) (fun y => b (R.win y)) φ S := by
  unfold atom
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, ← mul_sum]
  by_cases he : R.win x = R.win y
  · simp [he]
  · have hh : ∃ i ∈ R.vars (R.win x) ∪ R.vars (R.win y), x i ≠ y i := by
      by_contra! h
      apply he
      apply le_antisymm
      · exact R.first x (R.win y) fun i hi => (h i (mem_union_right _ hi)).trans (R.hit y i hi)
      · exact R.first y (R.win x) fun i hi => (h i (mem_union_left _ hi)).symm.trans (R.hit x i hi)
    obtain ⟨i,hi,hne⟩ := hh
    rw [kill p hp x y _ φ i hi hne, mul_zero, mul_zero]

theorem unmarked (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (φ : ℕ → ℝ) (S : Finset α) :
    mark P Q p T b c φ 0 S = φ S.card * fc P p b S * fc Q p c S := by
  have hz (A B : Finset α) : (A ⊆ S ∧ B ⊆ S ∧ (A ∪ B).card = 0) ↔ A = ∅ ∧ B = ∅ := by
    simp only [card_eq_zero, union_eq_empty]
    exact ⟨fun h => h.2.2, fun ⟨h,k⟩ => by simp [h,k]⟩
  have em (f : Bits α → ℝ) : masked T f ∅ = f := by ext x; simp [masked]
  simp only [mark, hz, ite_and, sum_ite_irrel, sum_const_zero]
  simp [diff, em]

theorem no_cut (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (φ : ℕ → ℝ) (S : Finset α)
    (hl : ∀ j, j ≤ S.card → φ j = 1) :
    atom P Q p T b c φ S = fc P p b S * fc Q p c S := by
  unfold atom fc
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [hl _ (card_le_card sdiff_subset)]
  ring

theorem decompose (P Q : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b c : Bits α → ℝ) (φ : ℕ → ℝ) (w d : ℕ) (hT : ∀ x, (T x).card ≤ w)
    (hl : ∀ j, j ≤ d → φ j = 1) (hh : ∀ j, 2*d < j → φ j = 0)
    (hm : ∀ S : Finset α, S.Nonempty → S.card ≤ 2*d+2*w →
      fc P p b S * fc Q p c S = 0) :
    (∑ S, atom P Q p T b c φ S) = (∑ x, P x * b x) * (∑ y, Q y * c y) +
      ∑ h ∈ (range (2*w+1)).erase 0, ∑ S : Finset α,
        if d < S.card ∧ S.card ≤ 2*d+2*w then mark P Q p T b c φ h S else 0 := by
  rw [sum_comm (s := (range (2*w+1)).erase 0)]
  have he : atom P Q p T b c φ ∅ = (∑ x, P x * b x) * (∑ y, Q y * c y) := by
    rw [no_cut _ _ _ _ _ _ _ _ (fun j hj => hl j (by simp at hj; omega))]
    simp [fc, char]
  rw [← he, ← add_sum_erase _ _ (mem_univ (∅ : Finset α))]
  congr 1
  symm
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset α))]
  simp only [card_empty, Nat.not_lt_zero, false_and, if_false, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro S hS
  have hne := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
  by_cases ht : d < S.card ∧ S.card ≤ 2*d+2*w
  · simp only [if_pos ht]
    have hzero : mark P Q p T b c φ 0 S = 0 := by
      rw [unmarked, mul_assoc, hm S hne ht.2, mul_zero]
    rw [← zero_add (∑ h ∈ (range (2*w+1)).erase 0, mark P Q p T b c φ h S),
        ← hzero, add_sum_erase _ (fun h => mark P Q p T b c φ h S) (show 0 ∈ range (2*w+1) by simp)]
    exact (expand_one P Q p T b c w hT φ S).symm
  · simp only [if_neg ht, sum_const_zero]
    symm
    by_cases hd : S.card ≤ d
    · rw [no_cut _ _ _ _ _ _ _ _ (fun j hj => hl j (hj.trans hd))]
      exact hm S hne (by omega)
    · apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro y _
      have hcard := card_union_le (T x) (T y)
      have hdif := le_card_sdiff (t := S) (s := T x ∪ T y)
      rw [hh _ (by have := hT x; have := hT y; omega)]
      ring
end
end DL
