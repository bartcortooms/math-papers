import DDigitTarget

/-! A common precision bound for the determinant, the product of the
digital feature sizes, and the residual second moment. -/
namespace Chow.Deg
noncomputable section

namespace CostProof

/-- Take a single polynomial scale X large enough to count the rows and
to bound the number of features divided by D+1. -/
private theorem size (d B D r m N : ℕ) (hB : 1000 ≤ B)
    (hr : r ≤ (B+1)^d) (hm : m ≤ r) (hN : N ≤ (B+1)^d + m*(2*(D+1))) :
    let X := B^(2*d+1)
    B ≤ X ∧ r+1 ≤ X ∧ N+1 ≤ X*(D+1) := by
  let Y := B^(2*d)
  have hY : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hy : (B+1)^d ≤ Y := by
    unfold Y
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hr' := hr.trans hy
  have hm' := hm.trans hr'
  have hX : 4*Y ≤ B^(2*d+1) := by
    rw [pow_succ, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, by omega, ?_⟩
  · rw [pow_succ]
    exact Nat.le_mul_of_pos_left B hY
  · have hn := hN.trans (Nat.add_le_add hy (Nat.mul_le_mul_right _ hm'))
    have ht := Nat.mul_le_mul_right (D+1) hX
    apply le_trans _ ht
    linarith only [hn, hY, Nat.zero_le (Y*D)]

private theorem count_exponent (X D e N : ℕ) (hx : 1000 ≤ X) (hd : 1 ≤ D)
    (he : 1 ≤ e) (hN : N+1 ≤ X*(D+1)) :
    (X+e)*N ≤ X^3*D*e := by
  have he₁ : X ≤ X*e := Nat.le_mul_of_pos_right _ he
  have he₂ : e ≤ X*e := Nat.le_mul_of_pos_left _ (by omega)
  have hn : N ≤ X*(2*D) :=
    (Nat.le_succ N).trans (hN.trans (Nat.mul_le_mul_left _ (by omega)))
  calc
    _ ≤ (2*(X*e)) * (X*(2*D)) := Nat.mul_le_mul (by omega) hn
    _ = 4 * (X^2*D*e) := by ring
    _ ≤ X * (X^2*D*e) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem product_exponent (X D e : ℕ) (hx : 1000 ≤ X)
    (hd : 1 ≤ D) (he : 1 ≤ e) :
    X^2*(2*(D+1)) + e*(10000*(D+1)) ≤ X^3*D*e := by
  have hX : 20000 ≤ X^2 :=
    (show 20000 ≤ (1000:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hx _)
  have h₁ : X^2*(2*(D+1)) ≤ 4*(X^2*D*e) := by
    calc
      _ ≤ X^2 * (4*D) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*(X^2*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ he)
  have h₂ : e*(10000*(D+1)) ≤ X^2*D*e := by
    rw [mul_comm e]
    apply Nat.mul_le_mul_right
    exact (show 10000*(D+1) ≤ 20000*D by omega).trans (Nat.mul_le_mul_right D hX)
  calc
    _ ≤ 5 * (X^2*D*e) := by omega
    _ ≤ X * (X^2*D*e) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem residual (J X B m : ℕ) (A T : ℝ) (hx : 1000 ≤ X) (hj : X^2 ≤ J)
    (hb : B ≤ X) (hm : m ≤ X) (ha : A^2*T ≤ (2:ℝ)^J) :
    2*(2:ℝ)^B + 2*(m:ℝ)^2 * (A^2*T) ≤ (2:ℝ)^(X*J) := by
  have hj' : X ≤ J := by
    rw [sq] at hj
    exact (Nat.le_mul_of_pos_right X (by omega : 0 < X)).trans hj
  have hm' : (m:ℝ)^2 ≤ (2:ℝ)^J := by
    exact_mod_cast ((Nat.pow_le_pow_left hm 2).trans hj).trans
      (Nat.lt_two_pow_self (n := J)).le
  have hb' : (2:ℝ)^B ≤ (2:ℝ)^(J+J) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (m:ℝ)^2*(A^2*T) ≤ (2:ℝ)^(J+J) := by
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans
      (mul_le_mul_of_nonneg_right hm' (by positivity))
  calc
    _ ≤ (2:ℝ)^2 * (2:ℝ)^(J+J) := by linarith only [hp, hb']
    _ = (2:ℝ)^(2+(J+J)) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      exact (show 2+(J+J) ≤ 4*J by omega).trans (Nat.mul_le_mul_right J (by omega))

theorem estimate (X B D e r m N : ℕ) (hB : 1000 ≤ B) (hd : 1 ≤ D)
    (he : 1 ≤ e) (hdlog : D+1 ≤ 2^e)
    (hb : B ≤ X) (hr : r+1 ≤ X) (hm : m ≤ X) (hn : N+1 ≤ X*(D+1)) :
    let L := (2:ℝ)^(X*(X^3*D*e))
    let T := ((D+1:ℕ):ℝ)^(10000*(D+1))
    let A := rangeBound r
    ((N:ℝ)+1)^N ≤ L ∧ (A^(2*(D+1))*T)^m ≤ L ∧
      2*(2:ℝ)^B + 2*(m:ℝ)^2 * (A^2*T) ≤ L := by
  let J := X^3*D*e
  let T := ((D+1:ℕ):ℝ)^(10000*(D+1))
  let A := rangeBound r
  have hx := hB.trans hb
  have hj : X^2 ≤ J := by
    exact (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 2 ≤ 3)).trans
      ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ he))
  have h₁ : A ≤ (2:ℝ)^(X^2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hr _)
  have h₂ : T ≤ (2:ℝ)^(e*(10000*(D+1))) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdlog) _
  have hp : A^(2*(D+1))*T ≤ (2:ℝ)^J := by
    have ht := mul_le_mul
      (pow_le_pow_left₀ (by unfold A rangeBound; positivity) h₁ (2*(D+1))) h₂
      (by unfold T; positivity) (by positivity)
    rw [← pow_mul, ← pow_add] at ht
    exact ht.trans (pow_le_pow_right₀ (by norm_num) (product_exponent X D e hx hd he))
  refine ⟨?_, ?_, ?_⟩
  · have hs : N+1 ≤ 2^(X+e) := by
      rw [pow_add]
      exact hn.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n := X)).le hdlog)
    have hs' : (N:ℝ)+1 ≤ (2:ℝ)^(X+e) := by exact_mod_cast hs
    apply (pow_le_pow_left₀ (by positivity) hs' N).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((count_exponent X D e N hx hd he hn).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  · apply (pow_le_pow_left₀ (by unfold A T rangeBound; positivity) hp m).trans
    rw [← pow_mul, mul_comm J]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hm)
  · apply residual J X B m A T hx hj hb hm
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by omega))
      (by unfold T; positivity)

end CostProof

theorem digital_cost : DigitalCost := by
  intro d _
  refine ⟨(2*d+1)*4, by omega, le_rfl, ?_⟩
  intro B D r m N hB hD hr hm hN
  obtain ⟨hx,hxr,hxn⟩ := CostProof.size d B D r m N hB hr hm hN
  have hh := CostProof.estimate _ B D (Nat.log 2 D+1) r m N hB (by omega)
    (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D)
    hx hxr (by omega) hxn
  have he : expcost ((2*d+1)*4) B D =
      B^(2*d+1) * ((B^(2*d+1))^3*D*(Nat.log 2 D+1)) := by
    rw [expcost, pow_mul]
    ring
  rw [he]
  exact hh

#print axioms digital_cost
end
end Chow.Deg
