import GainDefs
import TransferInputs

/-! Choose the first accepting child and pass its fair high-degree
bound from Boolean children to their shifted approximants. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewBridge
variable {ι : Type} [DecidableEq ι] [Fintype ι] {I : Type} [Fintype I]

/-- Replace the selector of the ordinary family by the least accepting
index, retaining the same approximants and restriction bounds. -/
theorem first_family [Nonempty I] [LinearOrder I] {d L : ℕ} {f : Fn ι} {u : I → Fn ι}
    (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp L)
    (hu : ∀ i, ∃ m : ℕ, (m:ℝ) ≤ Real.exp L ∧ Form d m (u i))
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hit : ∀ x, f x = 1 ↔ ∃ i, u i x = 1) :
    ∃ a : I → Fn ι, Family L (width d L) f a u (fun i => trunc (width d L) (u i)) ∧
      FirstPick a u := by
  classical
  obtain ⟨_, orig⟩ := form_family hd hl hd' hI hu hf hit
  let first (i : I) (x : Bits ι) := u i x = 1 ∧ ∀ j, j < i → u j x = 0
  let a (i : I) (x : Bits ι) := if first i x then (1:ℝ) else 0
  have ha : FirstPick a u := by
    intro i x
    simp [a, first]
  have bit (i : I) (x : Bits ι) : a i x = 0 ∨ a i x = 1 := by
    unfold a
    split <;> simp
  have unique (x : Bits ι) (i j : I) (hi : a i x = 1) (hj : a j x = 1) : i = j := by
    obtain ⟨ui, pi⟩ := (ha i x).mp hi
    obtain ⟨uj, pj⟩ := (ha j x).mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (zero_ne_one ((pj i h).symm.trans ui)).elim
    · exact h
    · exact (zero_ne_one ((pi j h).symm.trans uj)).elim
  refine ⟨a, ⟨orig.card, hf, orig.child, bit, unique, ?_, ?_,
    orig.miss, orig.low, orig.restricted⟩, ha⟩
  · intro x
    rcases hf x with h0 | h1
    · rw [h0]
      apply sum_eq_zero
      intro i _
      exact (bit i x).resolve_right fun hi =>
        zero_ne_one (h0.symm.trans ((hit x).mpr ⟨i, ((ha i x).mp hi).1⟩))
    · let S := univ.filter (fun i => u i x = 1)
      obtain ⟨i, hi⟩ := (hit x).mp h1
      have ne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let t := S.min' ne
      have ht : a t x = 1 := by
        refine (ha t x).mpr ⟨(mem_filter.mp (min'_mem _ ne)).2, ?_⟩
        intro j hj
        exact (orig.child j x).resolve_right fun uj =>
          (not_le_of_gt hj) (min'_le S j (mem_filter.mpr ⟨mem_univ _, uj⟩))
      rw [sum_eq_single_of_mem t (mem_univ t), ht, h1]
      intro j _ hj
      exact (bit j x).resolve_right (fun aj => hj (unique x j t aj ht))
  · intro i x
    rcases bit i x with h0 | h1
    · rw [h0, zero_mul]
    · rw [((ha i x).mp h1).1, mul_one]

private theorem tail_error (j : ℕ) (u v : Fn ι) :
    tailSq j u ≤ 2 * tailSq j v + 2 * ∑ x, Q ι x * (u x - v x)^2 := by
  let g : Fn ι := fun x => u x - v x
  have diff (S : Finset ι) : hat g S = hat u S - hat v S := by
    simp only [g, hat, mul_sub, sub_mul, sum_sub_distrib]
  have supp (S : Finset ι) (h : Fintype.card ι < S.card) : hat g S = 0 :=
    (not_lt_of_ge (card_le_univ S) h).elim
  have norm := gram (match_Q ι (2*Fintype.card ι)) (hat g) supp
  simp only [inversion] at norm
  have small : tailSq j g ≤ ∑ x, Q ι x * (u x - v x)^2 := by
    change tailSq j g ≤ ∑ x, Q ι x * (g x)^2
    rw [norm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ 2 * tailSq j v + 2 * tailSq j g := by
      unfold tailSq
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro S _
      rw [diff]
      linarith only [sq_nonneg (hat u S - 2*hat v S)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by norm_num))

/-- First select at x and then evaluate the chosen child at the shifted
input. The selector has squared norm at most one at each x. -/
theorem chosen_approx {L W j l : ℕ} {F : Fn ι} {pick f p : I → Fn ι}
    (hl : 1 ≤ l) (hlL : l ≤ L) (fam : Family L W F pick f p)
    (dr : Ready L W (Q ι) f p) (hg : Gain j l pick f) :
    ∀ v, tailSq j (chosen pick p v) ≤ Real.exp (-170*(l:ℝ)) := by
  intro v
  let e (i : I) (x : Bits ι) := p i (shift x v) - f i (shift x v)
  have point (x : Bits ι) :
      (chosen pick p v x - chosen pick f v x)^2 ≤ ∑ i, (e i x)^2 := by
    have expand : chosen pick p v x - chosen pick f v x = ∑ i, pick i x * e i x := by
      simp only [chosen, e, mul_sub, sum_sub_distrib]
    have norm : (∑ i, (pick i x)^2) ≤ 1 := by
      calc
        _ = ∑ i, pick i x := by
          apply sum_congr rfl
          intro i _
          rcases fam.bit i x with h | h <;> simp [h]
        _ = F x := fam.partition x
        _ ≤ 1 := by rcases fam.boolean x with h | h <;> simp [h]
    rw [expand]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun i => pick i x) (fun i => e i x)).trans
      (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) norm)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlL' : (l:ℝ) ≤ L := by exact_mod_cast hlL
  have err : (∑ x, Q ι x * (chosen pick p v x - chosen pick f v x)^2) ≤
      Real.exp (-192*(l:ℝ)) := by
    calc
      _ ≤ ∑ x, Q ι x * ∑ i, (e i x)^2 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point x) (fair_nn ι)
      _ = ∑ i, ∑ x, Q ι x * (e i x)^2 := by simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ _i : I, Real.exp (-200*(L:ℝ))^2 := sum_le_sum fun i _ => dr.approx i v
      _ ≤ Real.exp (2*(L:ℝ)) * Real.exp (-200*(L:ℝ))^2 := by
        rw [sum_const, nsmul_eq_mul, card_univ]
        exact mul_le_mul_of_nonneg_right fam.card (sq_nonneg _)
      _ ≤ _ := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith
  apply (tail_error j (chosen pick p v) (chosen pick f v)).trans
  calc
    _ ≤ 4 * Real.exp (-192*(l:ℝ)) := by linarith only [hg v, err]
    _ ≤ Real.exp 4 * Real.exp (-192*(l:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4:ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

#print axioms first_family
#print axioms chosen_approx

end
end CircuitTransfer
