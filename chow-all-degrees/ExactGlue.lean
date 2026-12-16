import ExactTarget
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine two positive-row certificates. The signs for each copied
certificate are determined by single coordinates of the original blocks. -/

namespace Chow.Exact
noncomputable section
open Finset
open scoped Classical

namespace GlueProof

private lemma bit_abs (b : Bool) : |bit b| = 1 := by cases b <;> simp [bit, zi]

private lemma unit_square {a : ℝ} (ha : |a| = 1) : a * a = 1 := by
  rw [← sq, ← sq_abs, ha, one_pow]

private lemma realize {ι : Type} (s : ι → ℝ) (hs : ∀ i, |s i| = 1) :
    ∃ x : Cube ι, ∀ i, bit (x i) = s i := by
  refine ⟨fun i => if s i = 1 then true else false, ?_⟩
  intro i
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hs i) with h | h
  · simp [h, bit, zi]
  · norm_num [h, bit, zi]

private def tilt {κ : Type} [Fintype κ] (h : κ → ℝ) (b : Cube κ) (j : κ) :=
  (Fintype.card κ : ℝ) * h j - bit (b j)

private lemma tilt_value {κ : Type} [Fintype κ] (h : κ → ℝ) (b z : Cube κ) :
    lin (tilt h b) z = (Fintype.card κ : ℝ) * (lin h z - 1) +
      ∑ j, (1 - bit (b j) * bit (z j)) := by
  simp only [lin, tilt, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

private lemma tilt_zero {κ : Type} [Fintype κ] (h : κ → ℝ) (b z : Cube κ)
    (hb : lin h b = 1) (c : ℝ) (hc : ∀ i, bit (z i) = c * bit (b i)) :
    lin (tilt h b) z = 0 := by
  have he : lin (tilt h b) b = 0 := by
    rw [tilt_value, hb]
    simp [unit_square (bit_abs _)]
  calc
    _ = c * lin (tilt h b) b := by
      unfold lin
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hc, mul_left_comm]
    _ = 0 := by rw [he, mul_zero]

private lemma tilt_gap {κ : Type} [Fintype κ] (h : κ → ℝ) (b z : Cube κ)
    (hz : 1 ≤ lin h z) (hne : z ≠ b) : 1 ≤ lin (tilt h b) z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hb : 1 ≤ 1 - bit (b i) * bit (z i) := by
    revert hi
    cases b i <;> cases z i <;> norm_num [bit, zi]
  have hn (j : κ) : 0 ≤ 1 - bit (b j) * bit (z j) := by
    cases b j <;> cases z j <;> norm_num [bit, zi]
  rw [tilt_value]
  exact (hb.trans (single_le_sum (f := fun j => 1 - bit (b j) * bit (z j))
    (fun j _ => hn j) (mem_univ i))).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hz)))

private lemma join_value {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℝ) (h : κ → ℝ)
    (x : Cube ι) (z : Cube κ) (T : ℝ) :
    lin (Sum.elim a (fun j => T * h j)) (Sum.elim x z) =
      lin a x + T * lin h z := by
  unfold lin
  rw [Fintype.sum_sum_type, mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]

private def total {ι α : Type} [Fintype α] (x : α → Cube ι) (u : ι) : ℝ :=
  ∑ i, bit (x i u)

variable {ι κ α γ : Type} [Fintype α] [Fintype γ]

private lemma split_total (z : γ → Cube κ) (b : Cube κ) (Q : Finset γ)
    (hQ : ∀ j ∉ Q, z j = b) (v : κ) :
    total z v = (∑ j : ↥Q, bit (z j.val v)) + ((Qᶜ.card : ℕ) : ℝ) * bit (b v) := by
  have he (j) (hj : j ∈ Qᶜ) : bit (z j v) = bit (b v) := by
    rw [hQ j (mem_compl.mp hj)]
  unfold total
  rw [← sum_add_sum_compl Q, sum_congr (rfl : Qᶜ = Qᶜ) he, sum_const, nsmul_eq_mul,
    sum_coe_sort Q (fun j => bit (z j v))]

/-- The first coordinate of the copied block supplies one signed unit per copy.
The second block specifies which unit each copy must supply. -/
private lemma copy_signs (x : α → Cube ι) (z : γ → Cube κ)
    (hx : ∀ u, |total x u| = 1) (hz : ∀ v, |total z v| = 1)
    (b : Cube κ) (Q : Finset γ) (hQ : ∀ j ∉ Q, z j = b) (u : ι) (v : κ) :
    Qᶜ.card ≤ Q.card + 1 ∧
      ∃ c : Option ↥Q × α → ℝ, (∀ i, |c i| = 1) ∧ (∑ i, c i) = (Qᶜ.card : ℝ) := by
  let δ : Option ↥Q → ℝ := fun o =>
    (match o with
      | none => total z v
      | some j => -bit (z j.val v)) * bit (b v)
  have hδ (o) : |δ o| = 1 := by
    cases o <;> simp [δ, abs_mul, bit_abs, hz]
  have hs : (∑ o, δ o) = (Qᶜ.card : ℝ) := by
    rw [Fintype.sum_option]
    simp only [δ, ← sum_mul, sum_neg_distrib]
    rw [split_total z b Q hQ v]
    rw [← add_mul, add_right_comm, add_neg_cancel, zero_add, mul_assoc,
      unit_square (bit_abs (b v)), mul_one]
  constructor
  · have hl : (Qᶜ.card : ℝ) ≤ ∑ _ : Option ↥Q, (1:ℝ) := by
      rw [← hs]
      exact sum_le_sum fun o _ => (le_abs_self _).trans_eq (hδ o)
    simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_coe,
      nsmul_eq_mul, mul_one] at hl
    exact_mod_cast hl
  · let c (p : Option ↥Q × α) := δ p.1 * (total x u * bit (x p.2 u))
    refine ⟨c, fun p => by simp [c, abs_mul, hδ, hx, bit_abs], ?_⟩
    rw [Fintype.sum_prod_type, ← hs]
    refine sum_congr rfl fun o _ => ?_
    simp only [c, ← mul_sum]
    change δ o * (total x u * total x u) = δ o
    rw [unit_square (hx u), mul_one]

variable [Fintype ι] [Fintype κ]

/-- Pair the non-minimizing rows with the negative first-block sum. Pair
all the copies of the first block with signed minimizing rows. -/
private lemma combine (a : ι → ℝ) (x : α → Cube ι) (hx : positiveRows a x)
    (z : γ → Cube κ) (hz : ∀ v, |total z v| = 1)
    (h : κ → ℝ) (hh : ∀ i, 1 ≤ lin h (z i))
    (b : Cube κ) (hb : lin h b = 1) (Q : Finset γ)
    (hQ : ∀ j ∉ Q, z j = b) (hQ' : ∀ j ∈ Q, z j ≠ b)
    (c : Option ↥Q × α → ℝ) (hc : ∀ p, |c p| = 1)
    (hs : (∑ p, c p) = (Qᶜ.card : ℝ)) :
    ∃ (g : ι ⊕ κ → ℝ) (X : ↥Q ⊕ (Option ↥Q × α) → Cube (ι ⊕ κ)), positiveRows g X := by
  obtain ⟨y, hy⟩ := realize (fun u => -total x u)
    (fun u => (abs_neg _).trans (hx.2 u))
  choose w hw using fun p => realize (fun v => c p * bit (b v))
    (fun v => by rw [abs_mul, hc, bit_abs, one_mul])
  let T := |lin a y| + 1
  let g : ι ⊕ κ → ℝ := Sum.elim a (fun v => T * tilt h b v)
  let X : ↥Q ⊕ (Option ↥Q × α) → Cube (ι ⊕ κ) :=
    Sum.elim (fun j => Sum.elim y (z j.val)) (fun p => Sum.elim (x p.2) (w p))
  refine ⟨g, X, ?_, ?_⟩
  · intro j
    cases j with
    | inl j =>
      change 0 < lin (Sum.elim a (fun v => T * tilt h b v)) (Sum.elim y (z j.val))
      rw [join_value]
      have hgap := tilt_gap h b (z j.val) (hh _) (hQ' _ j.property)
      have hT : 0 ≤ T := by unfold T; positivity
      have hl := le_mul_of_one_le_right hT hgap
      unfold T at hl
      linarith [neg_le_abs (lin a y)]
    | inr p =>
      change 0 < lin (Sum.elim a (fun v => T * tilt h b v)) (Sum.elim (x p.2) (w p))
      rw [join_value, tilt_zero h b (w p) hb (c p) (hw p), mul_zero, add_zero]
      exact hx.1 p.2
  · intro j
    rw [Fintype.sum_sum_type]
    cases j with
    | inl u =>
      simp only [X, Sum.elim_inl, Sum.elim_inr, hy, Fintype.sum_prod_type,
        sum_const, card_univ, nsmul_eq_mul, Fintype.card_option, Nat.cast_add, Nat.cast_one]
      change |(Fintype.card ↥Q:ℝ) * -total x u +
        ((Fintype.card ↥Q:ℝ) + 1) * total x u| = 1
      ring_nf
      exact hx.2 u
    | inr v =>
      simp only [X, Sum.elim_inl, Sum.elim_inr, hw, ← sum_mul, hs]
      rw [← split_total z b Q hQ v]
      exact hz v

end GlueProof

open GlueProof in
theorem glue : Minimize → Glue := by
  intro minimize a b C D ha hb hC hD hA hB
  obtain ⟨ι, α, _, _, f, x, hi, hα, hx⟩ := hA
  obtain ⟨κ, γ, _, _, g, z, hk, hγ, hz⟩ := hB
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card κ by omega)
  obtain ⟨h, j, hh, hj⟩ := minimize κ γ g z (by omega) hz
  let Q : Finset γ := univ.filter fun i => z i ≠ z j
  have hQ (i) (hi : i ∉ Q) : z i = z j := by simpa [Q] using hi
  have hQ' (i) (hi : i ∈ Q) : z i ≠ z j := (mem_filter.mp hi).2
  obtain ⟨hr, c, hc, hs⟩ := copy_signs x z hx.2 hz.2 (z j) Q hQ u v
  obtain ⟨a', X, hX⟩ := combine f x hx z hz.2 h hh (z j) hj Q hQ hQ' c hc hs
  let E := Fintype.card (↥Q ⊕ (Option ↥Q × α))
  have hE : E = Q.card + (Q.card + 1)*C := by
    simp only [E, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_coe, hα]
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE]
    exact (Nat.mul_pos (Nat.succ_pos Q.card) (show 0 < C from hC)).trans_le
      (Nat.le_add_left _ _)
  · exact ⟨ι ⊕ κ, ↥Q ⊕ (Option ↥Q × α), inferInstance, inferInstance, a', X,
      by rw [Fintype.card_sum, hi, hk], rfl, hX⟩
  · have hsize : D ≤ 2 * (Q.card + 1) := by
      have := Q.card_add_card_compl
      omega
    rw [hE]
    exact (Nat.mul_le_mul_left C hsize).trans (by nlinarith)

#print axioms glue
end
end Chow.Exact
