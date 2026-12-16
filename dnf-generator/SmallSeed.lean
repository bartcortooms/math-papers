import ExpectedSeed
import ExpectedTenth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SmallBias
open Finset
noncomputable section

private theorem digits (n : ℕ) : (n:ℝ) < 2 ^ (Nat.log 2 n + 1) := by
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

private theorem boundD (w l : ℕ) (hw : 1 ≤ w) (hl : (2:ℝ)*w < 2^l) :
    ⌈(400:ℝ)*w*(1 + Real.log (2*(w:ℝ)))^2 + 65536*w⌉₊ ≤
    400*w*(1+l)^2 + 65536*w := by
  have hp : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hp' : (1:ℝ) ≤ 2*w := by linarith
  have hlog := Real.log_le_log (by linarith : 0 < (2:ℝ)*w) hl.le
  rw [Real.log_pow] at hlog
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : Real.log (2*w) ≤ (l:ℝ) :=
    hlog.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg l)).trans_eq (mul_one _))
  apply Nat.ceil_le.mpr
  push_cast
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hp'))
      (add_le_add_right he _) 2) (by positivity)) _

private theorem boundA (w l D D' : ℕ) (hl : 2*w < 2^l) (hd : D ≤ D') :
    (((2*w+1:ℕ):ℝ) * 2^(3*D) * (2 * (128*(w:ℝ))^D)) ≤
      (2:ℝ)^(l+3*D'+1+(7+l)*D') := by
  have hw : ((2*w+1:ℕ):ℝ) ≤ 2^l := by exact_mod_cast Nat.succ_le_of_lt hl
  have hw' : (w:ℝ) ≤ 2^l := by push_cast at hw; linarith
  have hbase : 128*(w:ℝ) ≤ 2^(7+l) := by
    rw [pow_add]
    norm_num
    linarith
  have hpow : (128*(w:ℝ))^D ≤ (2^(7+l))^D' :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hd)
  rw [pow_add, pow_add _ _ 1, pow_add _ l, pow_mul _ (7+l), pow_one, mul_assoc _ 2]
  exact mul_le_mul (mul_le_mul hw (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    (by positivity)) (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity) (by positivity)

private theorem boundScale (A s y : ℝ) (ha : A ≤ y) (hs : s ≤ y) (ho : 1 ≤ y) :
    512*(1+s+2*A) ≤ 2^11 * y := by linarith

theorem fieldSize (n s b : ℕ) (hb : halfSeed n s ≤ b) :
    (n:ℝ) * scale s ^ 2 ≤ (2:ℝ)^b := by
  let w := Nat.log 2 s + 6
  let l := Nat.log 2 (2*w) + 1
  let D := 2*⌈(400:ℝ)*w*(1 + Real.log (2*(w:ℝ)))^2 + 65536*w⌉₊ + 2*w
  let D' := 2*(400*w*(1+l)^2 + 65536*w) + 2*w
  let C := w+l+3*D'+1+(7+l)*D'
  have hl : 2*w < 2^l := Nat.lt_pow_succ_log_self (by decide) _
  have hl' : 2*(w:ℝ) < 2^l := by exact_mod_cast hl
  have hd : D ≤ D' := by
    have := boundD w l (by unfold w; omega) hl'
    unfold D D'
    omega
  have hA := (boundA w l D D' hl hd).trans
    (pow_le_pow_right₀ (by norm_num) (show l+3*D'+1+(7+l)*D' ≤ C by unfold C; omega))
  have hs : (s:ℝ) ≤ 2^C :=
    (digits s).le.trans (pow_le_pow_right₀ (by norm_num) (by unfold C w; omega))
  have ho : (1:ℝ) ≤ 2^C := one_le_pow₀ (by norm_num)
  have he : scale s = 512*(1+(s:ℝ)+2*(((2*w+1:ℕ):ℝ)*2^(3*D)*(2*(128*(w:ℝ))^D))) := rfl
  have hc : scale s ≤ 2^(11+C) := by
    rw [he, pow_add _ 11 C]
    exact boundScale _ _ _ hA hs ho
  have hp : 0 ≤ scale s := by rw [he]; positivity
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
  change _ ≤ (2:ℝ)^(Nat.log 2 n + 1 + 2*(11+C))
  rw [pow_add _ (Nat.log 2 n + 1), Nat.mul_comm 2 (11+C), pow_mul _ (11+C)]
  exact mul_le_mul (digits n).le (pow_le_pow_left₀ hp hc _) (sq_nonneg _) (by positivity)

theorem seed_of_tenth (h : Tenth) : BinarySeed := by
  intro n s b hb K _ _ _ e he j vars val
  let ψ := fun x => if e.symm x j then (-1:ℝ) else 1
  have ha : ∀ x y, ψ (x + y) = ψ x * ψ y := by
    intro x y
    unfold ψ
    rw [he]
    cases e.symm x j <;> cases e.symm y j <;> norm_num
  have hn : ∃ a, ψ a = -1 := ⟨e (fun _ => true), by simp [ψ]⟩
  have hc : (Fintype.card K:ℝ) = 2^b := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_cast
  have ht := h K ψ ha hn n s vars val (by rw [hc]; exact fieldSize n s b hb)
  have eq (z : K) : decide (ψ z = 1) = !(e.symm z j) := by
    unfold ψ
    cases e.symm z j <;> norm_num
  dsimp only at ht ⊢
  simp_rw [eq, hc] at ht
  let f (u v : K) : ℝ := if ∃ a, ∀ i ∈ vars a, (!(e.symm (v * u ^ i.val) j)) = val a i
    then 1 else 0
  have sums : (∑ u, ∑ v, f (e u) (e v)) = ∑ u, ∑ v, f u v := by
    simp_rw [fun u => Equiv.sum_comp e (f (e u))]
    exact Equiv.sum_comp e (fun u => ∑ v, f u v)
  rw [← show (∑ u, ∑ v, f (e u) (e v)) = ∑ u, ∑ v, f u v from sums] at ht
  exact ht

end
end SmallBias
