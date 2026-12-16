import DLeadingTarget

/-! A single exponent covering the enlarged head, the new residual
second moment and the old mass threshold after one promotion. -/
namespace Chow.Deg.PromoteProof
noncomputable section

private theorem scale {B f s k N W : ℕ} (hB : B ≤ N) (hf : (f+1)^2 ≤ N)
    (hs : s ≤ N) (hk : k ≤ N) (hw : N*5+2 ≤ W) :
    2*(2:ℝ)^B + 2*(s:ℝ)^2 * ((rangeBound f)^2 * (2:ℝ)^k) ≤ (2:ℝ)^W := by
  let X := (2:ℝ)^N
  have hx : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hb' : (2:ℝ)^B ≤ X^5 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hB).trans
      (le_self_pow₀ hx (by decide : 5 ≠ 0))
  have hs' : (s:ℝ) ≤ X := by
    unfold X
    exact_mod_cast hs.trans (Nat.lt_two_pow_self (n := N)).le
  have hf' : rangeBound f ≤ X := pow_le_pow_right₀ (by norm_num) hf
  have hk' : (2:ℝ)^k ≤ X := pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ 2*X^5 + 2*X^2 * (X^2 * X) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hb' (by norm_num))
        (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs' _) (by norm_num)
      · exact mul_le_mul (pow_le_pow_left₀ (by unfold rangeBound; positivity) hf' _)
          hk' (by positivity) (by positivity)
    _ = (2:ℝ)^(N*5+2) := by rw [pow_add, pow_mul]; unfold X; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hw

def exponent (d b : ℕ) := 2*d+2*b+10+4

theorem bounds (d b : ℕ) {B D h f s : ℕ}
    (hB : 1000 ≤ B) (hD : B+3 ≤ D) (hh : h ≤ B) (hf : f ≤ (h+1)^d) (hs : s ≤ f) :
    let W := 2^(exponent d b * D)
    h + s * 2^(b*(D+2)) ≤ W ∧ 4*D ≤ W ∧
    2*(2:ℝ)^B + 2*(s:ℝ)^2 * ((rangeBound f)^2 * (2:ℝ)^(8*D+b*(D+2))) ≤ (2:ℝ)^W := by
  intro W
  let e := (2*d+2*b+10)*D
  let N := 2^e
  have he : D ≤ e := Nat.le_mul_of_pos_left _ (by omega)
  have hd : D ≤ N := he.trans (Nat.lt_two_pow_self (n := e)).le
  have hBD : B ≤ D := by omega
  have hb : b*(D+2) ≤ b*(2*D) := Nat.mul_le_mul_left b (by omega)
  have hk : 8*D + b*(D+2) ≤ e := by
    unfold e
    nlinarith only [hb, Nat.zero_le (d*D), Nat.zero_le D]
  have hfe : (D*d + 1)*2 ≤ e := by
    unfold e
    nlinarith only [Nat.zero_le (b*D), hB, hD]
  have hse : D*d + b*(D+2) ≤ e := by
    unfold e
    nlinarith only [hb, Nat.zero_le (d*D), Nat.zero_le D]
  have hW : 16*N ≤ W := by
    unfold W exponent
    rw [add_mul, pow_add, mul_comm 16]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 4 ≤ 4*D))
  have hf₀ : f ≤ 2^(D*d) := by
    rw [pow_mul]
    exact hf.trans (Nat.pow_le_pow_left
      ((show h+1 ≤ D by omega).trans (Nat.lt_two_pow_self (n := D)).le) _)
  have hf₁ : f+1 ≤ 2^(D*d+1) := by
    have := Nat.two_pow_pos (D*d)
    rw [pow_succ]
    omega
  have hf₂ : (f+1)^2 ≤ N := by
    refine (Nat.pow_le_pow_left hf₁ _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hfe
  have hs₀ : s * 2^(b*(D+2)) ≤ N := by
    refine (Nat.mul_le_mul_right _ (hs.trans hf₀)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hse
  have hs₁ : s ≤ N := (hs.trans hf₀).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨by omega, by omega, scale (hBD.trans hd) hf₂ hs₁
    (hk.trans (Nat.lt_two_pow_self (n := e)).le) (by omega)⟩

end
end Chow.Deg.PromoteProof
