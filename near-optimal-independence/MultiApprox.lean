import MultiDefs
import TransferSpectral
import TransferApprox
import TransferLaw
import TransferFinite

/-! From the common-tree restriction estimate to a high-precision
approximation. The log-size parameter r and precision u are separate. -/
namespace CircuitTransfer
open Finset Witness ReviewBridge

def multiWidth (d r u : ℕ) : ℕ := 8192 * (4^d * u) * (1024*r)^(d-1)

theorem width_ge_u (d r u : ℕ) (hr : 1 ≤ r) : u ≤ multiWidth d r u := by
  unfold multiWidth
  exact ((Nat.le_mul_of_pos_left u (by positivity : 0 < (4:ℕ)^d)).trans
    (Nat.le_mul_of_pos_left _ (by norm_num : 0 < (8192:ℕ)))).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

private theorem width_spectral {d r u : ℕ} (hr : 1 ≤ r) (hu : 1 ≤ u) :
    4*(((4^d*u:ℕ):ℝ)+1) ≤ multiSurvival d 1 r * (multiWidth d r u : ℝ) := by
  have low : (1:ℝ) ≤ ((4^d*u:ℕ):ℝ) := by
    exact_mod_cast (show 0 < (4:ℕ)^d * u by positivity)
  let B := 1024 * (r:ℝ)
  have pos : 0 < B := by unfold B; positivity
  have cancel : (1/B)^(d-1) * B^(d-1) = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ pos.ne', one_pow]
  calc
    _ ≤ (1/1024:ℝ) * (8192 * ((4^d*u:ℕ):ℝ)) := by linarith only [low]
    _ = (1/1024:ℝ) * (8192 * ((4^d*u:ℕ):ℝ)) * ((1/B)^(d-1) * B^(d-1)) := by
      rw [cancel, mul_one]
    _ = _ := by
      unfold multiSurvival multiP multiWidth B
      push_cast
      ring

theorem multi_approx (riskBound : MultiRisk) {ι : Type} [Fintype ι] [DecidableEq ι]
    {d n r u : ℕ} {P f : Fn ι} (hd : 1 ≤ d) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (hn : n ≤ 2^r) (hf : Form d n f) (s : Sample (multiWidth d r u) P) :
    (∑ x, P x * (trunc (multiWidth d r u) f x - f x)^2) ≤
      (n:ℝ)^2 * (16 * d * (1/2:ℝ)^u) := by
  have hp : 0 ≤ multiSurvival d 1 r := by unfold multiSurvival multiP; positivity
  have hq : multiSurvival d 1 r ≤ 1 := by
    have one : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold multiSurvival multiP
    exact mul_le_one₀ (by norm_num) (by positivity)
      (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  let E := 4 * (d:ℝ) * (1/2:ℝ)^u
  have tail {m : ℕ} {g : Fn ι} (hg : Form d m g) (hm : m ≤ 2^r) :
      (∑ S : Finset ι, if S.card = multiWidth d r u then (hat g S)^2 else 0) ≤ E := by
    apply (level_mass g hg.bit hp hq (width_spectral hr hu)).trans
    apply (mul_le_mul_of_nonneg_left (riskBound hd hr hu hm hg) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    unfold E
    ring
  apply (form_approx hd hf hn s.moments s.nn (show 0 ≤ E by unfold E; positivity) tail).trans_eq
  unfold E
  ring

#print axioms width_ge_u
#print axioms multi_approx

end CircuitTransfer
