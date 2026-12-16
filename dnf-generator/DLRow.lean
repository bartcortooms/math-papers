import DLBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The weighted absolute row estimate for the two-witness expansion.
An admissible mark B adds exactly h - |A| new positions to A.
The positions of A that it omits may be chosen arbitrarily.
-/
namespace DL
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

theorem row_bound (S A : Finset α) (h D : ℕ) (hA : A ⊆ S) (hS : S.card ≤ D)
    (z : ℝ) (hz : 0 < z) :
    (∑ B : Finset α, if B ⊆ S ∧ (A ∪ B).card = h then z^A.card / z^B.card else 0) ≤
      if A.card ≤ h then ((D:ℝ)/z)^(h-A.card) / ((h-A.card).factorial : ℝ) *
        (z+1)^A.card else 0 := by
  by_cases ha : A.card ≤ h
  · rw [if_pos ha, ← sum_filter]
    let k := h - A.card
    let rows := univ.filter fun B : Finset α => B ⊆ S ∧ (A ∪ B).card = h
    let code := fun B : Finset α => (B \ A, A \ B)
    let weight := fun t : Finset α × Finset α => z^t.2.card / z^k
    have inj : Function.Injective code := by
      intro B C hBC
      have h₁ : B \ A = C \ A := congrArg Prod.fst hBC
      have h₂ : A \ B = A \ C := congrArg Prod.snd hBC
      ext i
      have hx := Finset.ext_iff.mp h₁ i
      have hy := Finset.ext_iff.mp h₂ i
      simp only [mem_sdiff] at hx hy
      tauto
    have valid (B : Finset α) (hb : B ∈ rows) : B ⊆ S ∧ (A ∪ B).card = h :=
      (mem_filter.mp hb).2
    have add_size (B : Finset α) (hb : B ∈ rows) : (B \ A).card = k := by
      have he := card_sdiff_add_card B A
      rw [union_comm, (valid B hb).2] at he
      unfold k
      omega
    have hsub : rows.image code ⊆ S.powersetCard k ×ˢ A.powerset := by
      intro t ht
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
      have hu : A ∪ B ⊆ S := union_subset hA (valid B hb).1
      exact mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨sdiff_subset.trans (subset_union_right.trans hu), add_size B hb⟩,
        mem_powerset.mpr sdiff_subset⟩
    have hpow : (∑ E ∈ A.powerset, z^E.card) = (z+1)^A.card := by
      simpa only [prod_const] using (prod_add_one (f := fun _ : α => z) A).symm
    have hchoose : (S.card.choose k : ℝ) ≤ (D:ℝ)^k / (k.factorial : ℝ) :=
      (Nat.cast_le.mpr (Nat.choose_le_choose k hS)).trans (Nat.choose_le_pow_div k D)
    calc
      _ = ∑ t ∈ rows.image code, weight t := by
        rw [sum_image inj.injOn]
        apply sum_congr rfl
        intro B hb
        change z^A.card / z^B.card = z^(A \ B).card / z^k
        rw [div_eq_div_iff (pow_ne_zero _ hz.ne') (pow_ne_zero _ hz.ne'),
          ← pow_add, ← pow_add, ← add_size B hb, add_comm A.card,
          card_sdiff_add_card, card_sdiff_add_card, union_comm]
      _ ≤ ∑ t ∈ S.powersetCard k ×ˢ A.powerset, weight t :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold weight; positivity
      _ = (S.card.choose k : ℝ) * ((z+1)^A.card / z^k) := by
        simp only [sum_product, weight, ← sum_div, hpow, sum_const, nsmul_eq_mul,
          card_powersetCard]
        rw [mul_div_assoc]
      _ ≤ ((D:ℝ)^k / (k.factorial : ℝ)) * ((z+1)^A.card / z^k) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = _ := by
        change _ = ((D:ℝ)/z)^k / (k.factorial : ℝ) * (z+1)^A.card
        rw [div_pow]
        ring
  · rw [if_neg ha]
    apply le_of_eq
    apply sum_eq_zero
    intro B _
    apply if_neg
    rintro ⟨_,rfl⟩
    exact ha (card_le_card subset_union_left)

/-- Sum the row estimate over the possible sizes of A. -/
theorem row_sum (w h D : ℕ) (z : ℝ) (hz : 0 < z) :
    (∑ i ∈ range (h+1), ((D:ℝ)/z)^(h-i) / ((h-i).factorial : ℝ) * (z+1)^i *
      (w.choose i : ℝ)) ≤ ((D:ℝ)/z + w*(z+1))^h / (h.factorial : ℝ) := by
  rw [add_comm ((D:ℝ)/z), add_pow, sum_div]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ ≤ ((D:ℝ)/z)^(h-i) / ((h-i).factorial : ℝ) * (z+1)^i *
          ((w:ℝ)^i / (i.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div i w) (by positivity)
    _ = _ := by
      have hh : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_pos.ne'
      rw [Nat.cast_choose ℝ hi', mul_pow]
      field_simp

end DL
