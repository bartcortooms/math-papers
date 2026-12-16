import ExpectedRate
import TransferScale

/-! Explicit bounds on the number of terminals after unrolling and
the two error terms that accompany the finite transfer. -/
namespace CircuitTransfer

private theorem two_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  calc
    _ ≤ Real.exp 1 ^ n :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

private theorem terminal_count {M h : ℕ} (hm : M ≤ 2^h) (hh : 1 ≤ h) (d : ℕ) :
    ((M:ℝ)+1)^(d+1) ≤ 2^(2*((d+1)*h)) := by
  have double : M+1 ≤ 2^(2*h) := by
    calc
      _ ≤ 2^h + 2^h := Nat.add_le_add hm (show 0 < (2:ℕ)^h by positivity)
      _ = 2^(h+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  calc
    _ ≤ ((2:ℝ)^(2*h))^(d+1) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast double) _
    _ = _ := by rw [← pow_mul, show 2*h*(d+1) = 2*((d+1)*h) by ring]

private theorem cut_loss {l t : ℕ} {x : ℝ} (hx : x ≤ 2^t) (ht : l+3 ≤ t) :
    2*x*(1/2:ℝ)^(2*t) ≤ (1/2:ℝ)^l / 4 := by
  calc
    _ ≤ 2*2^t*(1/2:ℝ)^(2*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)
    _ = 2*(1/2:ℝ)^t := by
      rw [two_mul t, pow_add, ← mul_assoc, mul_assoc 2, ← mul_pow,
        show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, mul_one]
    _ ≤ 2*(1/2:ℝ)^(l+3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
        (by norm_num)
    _ = _ := by rw [pow_add]; ring

private theorem scale_loss {l L : ℕ} (h : l+4 ≤ L) :
    4*Real.exp (-198*(L:ℝ)) ≤ (1/2:ℝ)^l / 4 := by
  have le : ((l+4:ℕ):ℝ) ≤ L := by exact_mod_cast h
  calc
    _ ≤ 4*Real.exp (-((l+4:ℕ):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      linarith only [le, Nat.cast_nonneg (α := ℝ) L]
    _ ≤ 4*(1/2:ℝ)^(l+4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.exp_neg, one_div, inv_pow] using
        one_div_le_one_div_of_le (by positivity) (two_exp (l+4))
    _ = _ := by rw [pow_add]; ring

theorem size_fit {d h l M : ℕ} (hm : M ≤ 2^h) (hd : 1 ≤ d) (hl : 1 ≤ l) (hlh : l ≤ h) :
    1 ≤ AC.cut d h ∧ AC.cut d h ≤ AC.scale d h ∧ (d:ℝ) ≤ Real.exp (AC.scale d h) ∧
    ((AC.cut d h * (M+1)^(d+1) : ℕ):ℝ) ≤ Real.exp (AC.scale d h) ∧
    2*((M:ℝ)+1)^(d+1)*(1/2:ℝ)^(AC.cut d h) +
      (12*((1/2:ℝ)^l / 32) + 4*Real.exp (-198*(AC.scale d h:ℝ))) ≤ (1/2:ℝ)^l := by
  let t := 2*((d+1)*h)
  have cut : AC.cut d h = 2*t := by unfold AC.cut t; ring
  have scale : AC.scale d h = 8*t := by unfold AC.scale t; ring
  have dt : d+1 ≤ (d+1)*h := Nat.le_mul_of_pos_right _ (hl.trans hlh)
  have t4 : 4*h ≤ t := by
    rw [show 4*h = 2*(2*h) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h (by omega))
  have count : ((M:ℝ)+1)^(d+1) ≤ 2^t := terminal_count hm (hl.trans hlh) d
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have le : (d:ℝ) ≤ AC.scale d h := by exact_mod_cast (show d ≤ AC.scale d h by omega)
    linarith only [le, Real.add_one_le_exp (AC.scale d h)]
  · have le : ((AC.cut d h + t : ℕ):ℝ) ≤ AC.scale d h := by
      exact_mod_cast (show AC.cut d h + t ≤ AC.scale d h by omega)
    rw [Nat.cast_add] at le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp (AC.cut d h) * Real.exp t :=
        mul_le_mul (by linarith only [Real.add_one_le_exp (AC.cut d h)])
          (count.trans (two_exp _)) (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; exact le
  · rw [cut]
    have a := cut_loss count (by omega : l+3 ≤ t)
    have b := scale_loss (by omega : l+4 ≤ AC.scale d h)
    linarith only [a, b, show 0 < (1/2:ℝ)^l by positivity]

#print axioms size_fit

end CircuitTransfer
