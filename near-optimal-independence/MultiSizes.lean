import ExpectedRate
import TransferSizes

/-! Size and error estimates for the range h ≤ l ≤ (M+1)^D.
Here the exponent controlling terminal counts depends only on D and h. -/
namespace CircuitTransfer

private theorem terminals {M h : ℕ} (hm : M ≤ 2^h) (hh : 1 ≤ h) (D : ℕ) :
    (M+1)^D ≤ 2^(2*(D*h)) := by
  have size : M+1 ≤ 2^(2*h) := by
    calc
      _ ≤ 2^h + 2^h := Nat.add_le_add hm (show 0 < (2:ℕ)^h by positivity)
      _ = 2^(h+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  calc
    _ ≤ (2^(2*h))^D := Nat.pow_le_pow_left size D
    _ = _ := by rw [← pow_mul, show 2*h*D = 2*(D*h) by ring]

private theorem dyadic {x : ℝ} {a b k : ℕ} (hx : x ≤ 2^a) (fit : a+b ≤ k) :
    x * (1/2:ℝ)^k ≤ (1/2:ℝ)^b := by
  calc
    _ ≤ 2^a * (1/2:ℝ)^k := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ 2^a * (1/2:ℝ)^(a+b) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) fit) (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num,
        one_pow, one_mul]

theorem multi_sizes {M D h l : ℕ} (hm : M ≤ 2^h) (hd : 1 ≤ D) (hh : 1 ≤ h)
    (hl : h ≤ l) (hl' : l ≤ (M+1)^D) :
    1 ≤ 8*D*l ∧ 8*D*l ≤ 128*D*l ∧ 1 ≤ 16*D*h ∧
      8*D*l*(M+1)^D ≤ 2^(16*D*h) ∧
      2*((M:ℝ)+1)^D*(1/2:ℝ)^(8*D*l) ≤ (1/2:ℝ)^l / 2 ∧
      (((2:ℝ)^(16*D*h))^2*(16*D*(1/2:ℝ)^(128*D*l)) ≤ ((1/2:ℝ)^l / 4)^2) := by
  have dh : D ≤ D*h := Nat.le_mul_of_pos_right _ hh
  have dl : l ≤ D*l := Nat.le_mul_of_pos_left _ hd
  have both : D*h ≤ D*l := Nat.mul_le_mul_left D hl
  have depth : D ≤ 2^(D*h) := dh.trans (Nat.lt_two_pow_self (n := D*h)).le
  have count := terminals hm hh D
  have coef : 8*D*l*(M+1)^D ≤ 2^(16*D*h) := by
    calc
      _ ≤ 2^3 * 2^(D*h) * 2^(2*(D*h)) * 2^(2*(D*h)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl depth) (hl'.trans count)) count
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, ← pow_add, mul_assoc 16]
        exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
  refine ⟨?_, ?_, ?_, coef, ?_, ?_⟩
  · rw [mul_assoc]; omega
  · rw [mul_assoc, mul_assoc 128]; omega
  · rw [mul_assoc]; omega
  · have size : 2*((M:ℝ)+1)^D ≤ 2^(1+2*(D*h)) := by
      rw [pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by norm_num)
    calc
      _ ≤ (1/2:ℝ)^(l+1) := dyadic size (by rw [mul_assoc 8]; omega)
      _ = _ := by rw [pow_succ]; ring
  · have depth' : (D:ℝ) ≤ 2^(D*h) := by exact_mod_cast depth
    have size : ((2:ℝ)^(16*D*h))^2*(16*D) ≤ (2:ℝ)^((16*D*h)*2+(4+D*h)) := by
      rw [← pow_mul, pow_add, pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      norm_num
      linarith only [depth']
    rw [← mul_assoc]
    calc
      _ ≤ (1/2:ℝ)^((l+2)*2) := dyadic size (by rw [mul_assoc 16, mul_assoc 128]; omega)
      _ = _ := by rw [pow_mul, pow_add]; ring

#print axioms multi_sizes

end CircuitTransfer
