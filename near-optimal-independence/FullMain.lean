import ExpectedFull
import GainMain
import Extreme
import MultiSwitch
import MultiRisk
import MultiApprox
import MultiSizes
import TransferJoint

/-! All precisions, by taking the smoothed cutoff, the common
switching tree, or the direct pattern estimate in turn. -/
open private CircuitTransfer.trunc_mean from TransferJoint
open private AC.combine from GainMain

namespace CircuitTransfer
open Finset Witness ReviewBridge

theorem restriction_bound : MultiRisk := multi_risk multi_switch

private theorem from_square {ι : Type} [Fintype ι] [DecidableEq ι] {P f : Fn ι}
    {W : ℕ} (s : Sample W P) {b : ℝ} (hb : 0 ≤ b)
    (hs : (∑ x, P x * (trunc W f x - f x)^2) ≤ b^2) :
    |(∑ x, P x * f x) - ∑ x, Q ι x * f x| ≤ b := by
  let e (x : Bits ι) := trunc W f x - f x
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r := fun x => P x * e x) (f := P) (g := fun x => P x * (e x)^2)
    (fun x _ => s.nn x) (fun x _ => mul_nonneg (s.nn x) (sq_nonneg _))
    (fun _ _ => by ring)
  rw [s.total, one_mul] at cs
  change |(∑ x, P x * f x) - ∑ x, fair ι * f x| ≤ _
  rw [← CircuitTransfer.trunc_mean s.moments f, abs_sub_comm, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply le_of_sq_le_sq _ hb
  rw [sq_abs]
  exact cs.trans hs

theorem high_formula {ι : Type} [Fintype ι] [DecidableEq ι]
    {D n r u l : ℕ} {P f : Fn ι} (hd : 1 ≤ D) (hr : 1 ≤ r) (hu : 1 ≤ u)
    (hn : n ≤ 2^r) (hf : Form D n f) (s : Sample (multiWidth D r u) P)
    (fit : ((2:ℝ)^r)^2*(16*D*(1/2:ℝ)^u) ≤ ((1/2:ℝ)^l / 4)^2) :
    |(∑ x, P x * f x) - ∑ x, Q ι x * f x| ≤ (1/2:ℝ)^l / 4 := by
  apply from_square s (by positivity)
  have size : (n:ℝ) ≤ 2^r := by exact_mod_cast hn
  exact (multi_approx restriction_bound hd hr hu hn hf s).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) size 2)
      (by positivity)).trans fit)

#print axioms restriction_bound
#print axioms high_formula
end CircuitTransfer

namespace AC
open Finset Witness CircuitTransfer

set_option maxHeartbeats 800000 in
theorem high_independence {ι : Type} [Fintype ι] [DecidableEq ι] {M D h l : ℕ}
    (hM : 1 ≤ M) (hm : M ≤ 2^h) (hd : 1 ≤ D) (hh : 1 ≤ h) (hl : h ≤ l)
    (hl' : l ≤ (M+1)^D) (P F : Func ι) (hp : ∀ x, 0 ≤ P x) (ht : (∑ x, P x) = 1)
    (hmom : UniformThrough P (2*highWidth D h l)) (hc : Circuit M D F) :
    |(∑ x, P x * F x) - ∑ x, ((1/2:ℝ)^(Fintype.card ι)) * F x| ≤ (1/2:ℝ)^l := by
  obtain ⟨g,b,hg,rfl⟩ := hc
  obtain ⟨ct,cs,hr,size,loss,fit⟩ := multi_sizes hm hd hh hl hl'
  let W := multiWidth D (16*D*h) (128*D*l)
  have sr : Sample W P := ⟨hp, ht, hmom⟩
  have sq := fair_sample ι W
  have sub : 8*D*l ≤ 2*W :=
    (cs.trans (width_ge_u D _ _ hr)).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨n,f,nf,form,err⟩ := unroll hg ct hM
  have errP := err P hp (match_down sr.moments sub)
  have errQ := err (Q ι) sq.nn (match_down sq.moments sub)
  have core := high_formula hd hr (ct.trans cs) (nf.trans size) form sr fit
  have fair_eq : ((1/2:ℝ)^(Fintype.card ι)) = fair ι := by simp [fair]
  rw [fair_eq]
  rw [mul_assoc 2 (((M:ℝ)+1)^D)] at loss
  have goal := AC.combine _ _ _ _ _ _ ((1/2:ℝ)^l) errP errQ core
    (by linarith only [loss,show 0 ≤ (1/2:ℝ)^l by positivity])
  cases b
  · exact goal
  · change |(∑ x, P x * (1-g x)) - ∑ x, Q ι x * (1-g x)| ≤ _
    rw [CircuitTransfer.complement P (Q ι) g ht sq.total]
    exact goal

theorem all_errors : AllErrors := by
  intro ι _ _ M d h l hM hm hd hh hl P F hp ht hu hf
  unfold fullBudget at hu
  by_cases small : l ≤ h
  · rw [if_pos small] at hu
    exact accurate_independence hM hm hd hl small P F hp ht hu hf
  rw [if_neg small] at hu
  by_cases huge : (M+1)^(d+1) ≤ l
  · rw [if_pos huge] at hu
    exact extreme_independence hM huge P F hp ht hu hf
  rw [if_neg huge] at hu
  exact high_independence hM hm (by omega) hh (by omega) (by omega) P F hp ht hu hf

#print axioms high_independence
#print axioms all_errors
end AC
