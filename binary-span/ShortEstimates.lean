import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Counts used to find short binary representations.  The estimates are first
proved over the naturals, and are converted to real bounds only at the end.
-/

namespace SharpSpan
open Finset
noncomputable section

def shortSmall (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) :=
  (univ : Finset (Finset α)).filter (fun S => S.card ≤ 2 * L)

def shortLayer {α : Type} [Fintype α] [DecidableEq α] (a : ℕ) (S : Finset α) :=
  ((univ : Finset α).powersetCard a).filter (fun T => S ⊆ T)

variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

theorem shortLayer_card {a : ℕ} (S : Finset α) (ha : S.card ≤ a) :
    (shortLayer a S).card = (Fintype.card α - S.card).choose (a-S.card) := by
  let U := (univ : Finset α)
  let B := (U \ S).powersetCard (a - S.card)
  have dis (T : Finset α) (ht : T ∈ B) : Disjoint T S := by
    exact disjoint_left.mpr fun _ hi => (mem_sdiff.mp ((mem_powersetCard.mp ht).1 hi)).2
  have he : (shortLayer a S).card = B.card := by
    refine card_bij' (fun T _ => T \ S) (fun T _ => T ∪ S) ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨hu,hs⟩ := mem_filter.mp ht
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro i hi
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
      · rw [card_sdiff_of_subset hs, (mem_powersetCard.mp hu).2]
    · intro T ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_right⟩
      rw [card_union_of_disjoint (dis T ht), (mem_powersetCard.mp ht).2,
        Nat.sub_add_cancel ha]
    · exact fun _ ht => sdiff_union_of_subset (mem_filter.mp ht).2
    · exact fun T ht => union_sdiff_cancel_right (dis T ht)
  rw [he, card_powersetCard, card_sdiff_of_subset (show S ⊆ U from subset_univ _),
    show U.card = Fintype.card α from card_univ]

private theorem small_count (L : ℕ) (hp : 0 < Fintype.card α) :
    (shortSmall α L).card ≤ (2*L+1) * (Fintype.card α)^(2*L) := by
  let U := (univ : Finset α)
  let I := range (2*L+1)
  have hs : shortSmall α L ⊆ I.biUnion (fun j => U.powersetCard j) := by
    intro S h
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ I, (Fintype.card α)^(2*L) := by
      refine sum_le_sum fun j hj => ?_
      rw [card_powersetCard, show U.card = Fintype.card α from card_univ]
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_right hp (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [sum_const, smul_eq_mul, show I.card = 2*L+1 from card_range _]

private theorem choose_lower {n k b : ℕ} (h : k*b ≤ n+1-k) :
    b^k ≤ n.choose k := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  calc
    _ ≤ b^k * k^k := Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
    _ = (k*b)^k := by rw [mul_pow,mul_comm]
    _ ≤ (n+1-k)^k := Nat.pow_le_pow_left h _
    _ ≤ n.descFactorial k := Nat.pow_sub_le_descFactorial n k
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private theorem choose_ratio {m a s D : ℕ} (hs : 1 ≤ s) (ha : s ≤ a)
    (ham : a ≤ m) (hD : 3*a*D ≤ m+1-s) :
    3 * (m-s).choose (a-s) * D^s ≤ m.choose a := by
  have hsmall : 3 * a.choose s * D^s ≤ m.choose s := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos s)
    calc
      _ = 3 * a.descFactorial s * D^s := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ 3^s * a^s * D^s := by
        have h3 : 3 ≤ 3^s := (pow_one (3:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) hs)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 (Nat.descFactorial_le_pow _ _))
      _ = (3*a*D)^s := by rw [mul_pow,mul_pow]
      _ ≤ (m+1-s)^s := Nat.pow_le_pow_left hD _
      _ ≤ m.descFactorial s := Nat.pow_sub_le_descFactorial m s
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (ha.trans ham))
  calc
    _ = 3 * (m.choose s * (m-s).choose (a-s)) * D^s := by ring
    _ = m.choose a * (3 * a.choose s * D^s) := by rw [← Nat.choose_mul ha]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsmall

private theorem scale_counts {m s : ℕ} (hL : 256 ≤ L) (hm : m = 2^34 * L^2)
    (hs : s ≤ 2*L) :
    4 * m^(4*L) * m^(4*L) ≤ (m-s).choose (32*L-s) := by
  have hb : 0 < 2^17 * L := by
    have : 0 < L := by omega
    positivity
  have hb2 : (2^17 * L)^2 = m := by rw [hm]; ring
  have hL2 : L ≤ L^2 := by nlinarith
  have big : 32*L*(2^17*L) + 32*L ≤ m := by rw [hm]; nlinarith
  have hm4 : 4 ≤ m := by omega
  have hstep : (32*L-s)*(2^17*L) ≤ m-s+1-(32*L-s) := by
    have := Nat.mul_le_mul_right (2^17*L) (Nat.sub_le (32*L) s)
    omega
  calc
    _ ≤ m * m^(4*L) * m^(4*L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm4)
    _ = m^(1+4*L+4*L) := by rw [pow_add, pow_add _ 1, pow_one]
    _ = (2^17 * L)^(2*(1+4*L+4*L)) := by rw [pow_mul, hb2]
    _ ≤ (2^17 * L)^(32*L-s) := Nat.pow_le_pow_right hb (by omega)
    _ ≤ _ := choose_lower hstep

theorem short_estimates (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (K : ℝ) (hK : K = (Fintype.card α : ℝ)^(4*L)) :
    3 * ((shortSmall α L).card : ℝ) + 1 < K ∧
    (∀ S ∈ shortSmall α L, 4*K*K ≤ ((shortLayer (32*L) S).card : ℝ)) ∧
    (∀ S ∈ shortSmall α L, S ≠ ∅ →
      3 * ((shortLayer (32*L) S).card : ℝ) ≤
      ((shortLayer (32*L) (∅ : Finset α)).card : ℝ) * (1 / (2^27 * (L:ℝ)))^S.card) := by
  have hLp : 0 < L := by omega
  have hL2 : L ≤ L^2 := by nlinarith
  have hm32 : 32*L ≤ Fintype.card α := by rw [hm]; nlinarith
  have hp : 0 < Fintype.card α := by omega
  refine ⟨?_,?_,?_⟩
  · have h0 := small_count L hp
    have hl : 3*(2*L+1)+2 ≤ Fintype.card α := by omega
    have hx : 0 < (Fintype.card α)^(2*L) := Nat.pow_pos hp
    have hb : 3 * (shortSmall α L).card + 1 < (Fintype.card α)^(4*L) := by
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right hp
        (show 2*L + 1 ≤ 4*L by omega))
      rw [pow_succ]
      nlinarith only [h0,hx,Nat.mul_le_mul_left ((Fintype.card α)^(2*L)) hl]
    rw [hK]
    exact_mod_cast hb
  · intro S hS
    have hs : S.card ≤ 2*L := (mem_filter.mp hS).2
    rw [shortLayer_card S (by omega),hK]
    exact_mod_cast scale_counts hL hm hs
  · intro S hS ne
    have hs : S.card ≤ 2*L := (mem_filter.mp hS).2
    have one : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have hD : 3*(32*L)*(2^27*L) ≤ Fintype.card α + 1 - S.card := by
      have hh : 3*(32*L)*(2^27*L) + 2*L ≤ Fintype.card α := by rw [hm]; nlinarith
      omega
    have rat := choose_ratio one (by omega) hm32 hD
    rw [shortLayer_card S (by omega), shortLayer_card ∅ (by simp), card_empty,
      Nat.sub_zero, Nat.sub_zero, div_pow, one_pow, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity)]
    exact_mod_cast rat

end
end SharpSpan
