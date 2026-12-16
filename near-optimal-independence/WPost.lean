import WChebDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use the three-term recurrence for multiplication by the grid variable.
The same induction proves vanishing below an index and the formula for
postprocessing a translated power. No interpolation uniqueness is needed.
-/
namespace Witness
noncomputable section
open Finset

namespace Post

private def test {ι : Type} [Fintype ι] (x c : ι → ℝ) (δ : ℝ) (j k : ℕ) :=
  ∑ i, c i * ((1 - δ + δ * x i)^j * tc (x i) k)

/-- In the triangular region j + k ≤ d, the initial row and multiplication
recurrence determine the integral of each translated power times tc k. -/
private theorem transfer {ι : Type} [Fintype ι] (x c : ι → ℝ) (δ : ℝ)
    (d : ℕ) (Q : ℕ → ℕ → ℝ)
    (initial : ∀ k, k ≤ d → test x c δ 0 k = Q 0 k)
    (first : ∀ j, Q (j+1) 0 = (1-δ)*Q j 0 + δ/2*Q j 1)
    (rest : ∀ j k, Q (j+1) (k+1) = (1-δ)*Q j (k+1) + δ/4*(Q j (k+2) + Q j k))
    (j k : ℕ) (h : j+k ≤ d) : test x c δ j k = Q j k := by
  induction j generalizing k with
  | zero => exact initial k (by omega)
  | succ j ih =>
    cases k with
    | zero =>
      rw [first, ← ih 0 (by omega), ← ih 1 (by omega)]
      simp only [test, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      simp only [tc]
      ring
    | succ k =>
      rw [rest, ← ih (k+1) (by omega), ← ih (k+2) (by omega), ← ih k (by omega)]
      simp only [test, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      simp only [tc]
      ring

/-- Coefficients after multiplication by 1+δy. -/
private def raise (δ : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | b+1 => f (b+1) + δ*f b

private def base (δ : ℝ) (a b : ℕ) := δ^b * (a.choose b : ℝ)

private theorem base_succ (δ : ℝ) (a : ℕ) : base δ (a+1) = raise δ (base δ a) := by
  funext b
  cases b with
  | zero => simp [base,raise]
  | succ b =>
    simp only [raise,base,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
    ring

/-- The b-th coefficient of (1+δy)^a times tc (1+y) k. -/
private def table (δ : ℝ) (a : ℕ) : ℕ → ℕ → ℝ
  | 0 => base δ a
  | 1 => fun b => 2 * raise 1 (base δ a) b
  | k+2 => fun b => 4 * raise 1 (table δ a (k+1)) b - table δ a k b

private theorem table_succ (δ : ℝ) (a k : ℕ) :
    table δ (a+1) k = raise δ (table δ a k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact base_succ δ a
  | one =>
    rw [table,table,base_succ]
    funext b
    cases b with
    | zero => rfl
    | succ b => cases b <;> simp only [raise] <;> ring
  | more k hk hk' =>
    rw [table,table,hk,hk']
    funext b
    cases b with
    | zero => rfl
    | succ b => cases b <;> simp only [raise] <;> ring

private theorem raise_bound {δ L : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {f : ℕ → ℝ}
    (h : ∀ b, |f b| ≤ L) (b : ℕ) : |raise δ f b| ≤ 2*L := by
  cases b with
  | zero =>
    rw [raise]
    linarith [h 0, abs_nonneg (f 0)]
  | succ b =>
    rw [raise]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg h0, two_mul]
    exact add_le_add (h _) ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (h b))

private theorem base_bound {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a b : ℕ) :
    |base δ a b| ≤ 2^a := by
  induction a generalizing b with
  | zero => cases b <;> simp [base]
  | succ a ih =>
    rw [base_succ,pow_succ']
    exact raise_bound h0 h1 ih b

private theorem table_bound {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (a k b : ℕ) :
    |table δ a k b| ≤ 2^a * 9^k := by
  induction k using Nat.twoStepInduction generalizing b with
  | zero => simpa only [table,pow_zero,mul_one] using base_bound h0 h1 a b
  | one =>
    rw [table,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),pow_one]
    have h := raise_bound (δ := 1) zero_le_one le_rfl (base_bound h0 h1 a) b
    linarith only [h, show 0 ≤ (2:ℝ)^a by positivity]
  | more k hk hk' =>
    rw [table]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    have h := raise_bound (δ := 1) zero_le_one le_rfl hk' b
    rw [pow_succ (9:ℝ) (k+1)]
    rw [pow_succ (9:ℝ) k] at h ⊢
    linarith only [h, hk b, show 0 ≤ (2:ℝ)^a * 9^k by positivity]

end Post
open Post

theorem grid_vanish : GridVanish := by
  intro W g k j hk hj
  have init (m) (hm : m ≤ j) : test g.node (g.wt k) 1 0 m = 0 := by
    simp only [test, pow_zero, one_mul, g.dual k m hk (by omega),
      if_neg (show m ≠ k by omega)]
  have h := transfer g.node (g.wt k) 1 j (fun _ _ => 0) init
    (by intros; ring) (by intros; ring) j 0 (by omega)
  simpa only [test, sub_self, zero_add, one_mul, tc, mul_one] using h

theorem post_exists : PostExists := by
  intro W g a b δ h0 h1
  let c (i : Fin g.size) := ∑ k ∈ range (W+1), table δ a k b * g.wt k i
  have pair (f : Fin g.size → ℝ) : (∑ i, c i*f i) =
      ∑ k ∈ range (W+1), table δ a k b * ∑ i, g.wt k i * f i := by
    simp only [c, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  let Q := fun j k => table δ (j+a) k b
  have init (k : ℕ) (hk : k ≤ W) : test g.node c δ 0 k = Q 0 k := by
    simp only [test,pow_zero,one_mul,Q,zero_add]
    rw [pair (fun i => tc (g.node i) k)]
    calc
      _ = ∑ m ∈ range (W+1), table δ a m b * (if k = m then 1 else 0) := by
        apply sum_congr rfl
        intro m hm
        rw [g.dual m k (Nat.le_of_lt_succ (mem_range.mp hm)) hk]
      _ = _ := by simp [mul_ite,mem_range,Nat.lt_succ_of_le hk]
  have first (j : ℕ) : Q (j+1) 0 = (1-δ)*Q j 0 + δ/2*Q j 1 := by
    unfold Q
    rw [show j+1+a = j+a+1 by omega, table_succ]
    cases b <;> simp only [table,raise] <;> ring
  have rest (j k : ℕ) :
      Q (j+1) (k+1) = (1-δ)*Q j (k+1) + δ/4*(Q j (k+2) + Q j k) := by
    unfold Q
    rw [show j+1+a = j+a+1 by omega, table_succ]
    cases b <;> simp only [table,raise] <;> ring
  refine ⟨fun k => table δ a k b, fun k _ => table_bound h0 h1 a k b, ?_⟩
  intro j hj
  rw [← pair (fun i => (1-δ+δ*g.node i)^j)]
  simpa only [test,tc,mul_one,Q,table,base] using
    transfer g.node c δ W Q init first rest j 0 (by omega)

#print axioms grid_vanish
#print axioms post_exists

end
end Witness
