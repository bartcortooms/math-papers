import TransferRisk
import TransferSpectral

/-! An explicit common width for the restriction and Fourier level
estimates. The factor 2²¹ leaves room for the additive one in 4(D+1). -/
namespace CircuitTransfer
open Finset Witness

def width (d L : ℕ) : ℕ := 2^21 * L * (128*(2048*L))^(d-1)

theorem width_ge (d L : ℕ) : L ≤ width d L := by
  by_cases hz : L = 0
  · subst L
    exact Nat.zero_le _
  have pos := Nat.pos_of_ne_zero hz
  unfold width
  exact (Nat.le_mul_of_pos_left L (by positivity : 0 < (2:ℕ)^21)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem width_fit {d L : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ L) :
    4*(((2048*L:ℕ):ℝ)+1) ≤ survival d (2048*L) * (width d L:ℝ) := by
  cases d with
  | zero => omega
  | succ e =>
    have low : (1:ℝ) ≤ L := by exact_mod_cast hl
    let B := 128 * (2048*(L:ℝ))
    have pos : 0 < B := by unfold B; positivity
    have cancel : (1/B)^e * B^e = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ pos.ne', one_pow]
    unfold survival width
    rw [Nat.succ_sub_one]
    push_cast
    calc
      _ ≤ (1/128:ℝ) * (2^21 * L) := by linarith only [low]
      _ = (1/128:ℝ) * (2^21 * L) * ((1/B)^e * B^e) := by rw [cancel, mul_one]
      _ = _ := by unfold B; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem form_restricted {d n L : ℕ} {f : Fn ι} (hd : 1 ≤ d) (hl : 1 ≤ L)
    (hd' : (d:ℝ) ≤ Real.exp L) (hn : (n:ℝ) ≤ Real.exp (2*L)) (hf : Form d n f) :
    Restricted f L (width d L) 2048 (1/2) := by
  intro p hp hu
  have hD : 1 ≤ 2048*L := by omega
  have hW : (0:ℝ) < width d L := by exact_mod_cast hl.trans (width_ge d L)
  have small : p ≤ survival d (2048*L) := by
    refine hu.trans ((div_le_iff₀ hW).mpr ?_)
    apply le_trans _ (width_fit hd hl)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) L]
  have depth : ⌊2048*(L:ℝ)⌋₊ = 2048*L := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2048*L)
  rw [depth]
  apply (risk_mono f (2048*L) hp small (survival_le_one d _ hD)).trans
  apply ((form_risk hf hd hD).trans (risk_small hl hd' hn)).trans
  rw [Real.exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) L]

theorem form_level {d n L : ℕ} {f : Fn ι} (hd : 1 ≤ d) (hl : 1 ≤ L)
    (hd' : (d:ℝ) ≤ Real.exp L) (hn : (n:ℝ) ≤ Real.exp (2*L)) (hf : Form d n f) :
    (∑ S : Finset ι, if S.card = width d L then (hat f S)^2 else 0) ≤
      2*Real.exp (-800*(L:ℝ)) := by
  have hD : 1 ≤ 2048*L := by omega
  apply (level_mass f hf.bit (survival_pos d _ hD).le (survival_le_one d _ hD)
    (width_fit hd hl)).trans
  exact mul_le_mul_of_nonneg_left ((form_risk hf hd hD).trans (risk_small hl hd' hn))
    (by norm_num)

#print axioms width_ge
#print axioms width_fit
#print axioms form_restricted
#print axioms form_level

end CircuitTransfer
