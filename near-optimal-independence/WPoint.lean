import WDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Evaluate the marked derivative by postprocessing the grid coefficients.
Cauchy–Schwarz with weights 2⁻ᵏ charges each squared coefficient 2ᵏ · 9²ᵏ.
-/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ}

private theorem half_sum (n : ℕ) : (∑ k ∈ range n, (1/2:ℝ)^k) ≤ 2 := by
  have eq : (∑ k ∈ range n, (1/2:ℝ)^k) + 2 * (1/2:ℝ)^n = 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih]
  linarith only [eq, show 0 ≤ (1/2:ℝ)^n by positivity]

private theorem weighted (a : ℕ) (f q : ℕ → ℝ)
    (hq : ∀ k, k ≤ W → |q k| ≤ 2^a * 9^k) :
    (∑ k ∈ range (W+1), q k * f k)^2 ≤
      2 * 4^a * ∑ k ∈ range (W+1), (162:ℝ)^k * (f k)^2 := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (range (W+1))
    (r := fun k => q k * f k) (f := fun k => (1/2:ℝ)^k)
    (g := fun k => (2:ℝ)^k * (q k * f k)^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun k _ => by rw [← mul_assoc, ← mul_pow]; norm_num)
  have pw (x : ℝ) (k : ℕ) : (x^k)^2 = (x^2)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
  rw [mul_assoc]
  apply cs.trans
  refine mul_le_mul (half_sum _) ?_ (sum_nonneg fun _ _ => by positivity) (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have h := pow_le_pow_left₀ (abs_nonneg _) (hq k (Nat.le_of_lt_succ (mem_range.mp hk))) 2
  rw [sq_abs] at h
  rw [mul_pow (q k)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sq_nonneg (f k)))
    (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) k)).trans
  rw [mul_pow, pw 2 a, pw 9 k, show (2:ℝ)^2 = 4 by norm_num,
    show (162:ℝ) = 2 * 9^2 by norm_num, mul_pow]
  exact le_of_eq (by ring)

theorem point_energy (post : PostExists) (G : Grid W) (a b : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (g : Fn ι) (hg : low g W) (x : Bits ι)
    (he : ∀ k, k ≤ W → δ^a * (∑ A : Finset ι, if A.card = a then (aux G k δ g x A)^2 else 0)
      ≤ 4^a * B G k δ g x) :
    δ^(a+2*b) * energy g a b x ≤
      2 * 16^a * ∑ k ∈ range (W+1), (162:ℝ)^k * B G k δ g x := by
  obtain ⟨q, hq, ev⟩ := post G a b δ hd hu
  have mark (A : Finset ι) (ha : A.card = a) :
      (∑ k ∈ range (W+1), q k * aux G k δ g x A) = δ^b * marked g A b x := by
    unfold aux marked
    conv_lhs =>
      arg 2
      ext k
      rw [mul_sum]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro U _
    by_cases sub : A ⊆ U
    · by_cases h : U.card ≤ W
      · have e := ev (U.card-A.card) (by omega)
        rw [← ha, Nat.sub_add_cancel (card_le_card sub)] at e
        simp only [if_pos sub]
        calc
          _ = (hat g U * chi U x) * (∑ k ∈ range (W+1), q k *
              ∑ s, G.wt k s * (1 - δ + δ * G.node s)^(U.card-A.card)) := by
            conv_rhs => rw [mul_sum]
            exact sum_congr rfl fun k _ => mul_left_comm _ _ _
          _ = _ := by rw [e]; ring
      · simp [hg U (not_le.mp h)]
    · simp [sub]
  calc
    _ = δ^a * ∑ A : Finset ι, if A.card = a then (δ^b * marked g A b x)^2 else 0 := by
      rw [pow_add, Nat.mul_comm 2 b, pow_mul, mul_assoc, energy]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro A _
      split <;> ring
    _ ≤ 2 * 4^a * ∑ k ∈ range (W+1), (162:ℝ)^k *
          (δ^a * ∑ A : Finset ι, if A.card = a then (aux G k δ g x A)^2 else 0) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro A _
      by_cases ha : A.card = a
      · simp only [if_pos ha, ← mark A ha]
        apply (mul_le_mul_of_nonneg_left (weighted a (fun k => aux G k δ g x A) q hq)
          (pow_nonneg hd a)).trans
        simp only [mul_sum]
        exact le_of_eq (sum_congr rfl fun k _ => by ring)
      · simp [ha]
    _ ≤ 2 * 4^a * ∑ k ∈ range (W+1), (162:ℝ)^k * (4^a * B G k δ g x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (he k (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [show (16:ℝ)^a = 4^a * 4^a by rw [← mul_pow]; norm_num]
      ring

theorem beyond (a b : ℕ) (h : 2*W < a+b) (g : Fn ι) (hg : low g W) (x : Bits ι) :
    energy g a b x = 0 := by
  apply sum_eq_zero
  intro A _
  by_cases ha : A.card = a
  · have m : marked g A b x = 0 := by
      apply sum_eq_zero
      intro U _
      by_cases sub : A ⊆ U
      · by_cases hW : W < U.card
        · simp [hg U hW]
        · have := card_le_card sub
          simp [Nat.choose_eq_zero_of_lt (show U.card < b by omega)]
      · simp [sub]
    simp [ha, m]
  · simp [ha]

#print axioms point_energy
#print axioms beyond

end
end Witness
