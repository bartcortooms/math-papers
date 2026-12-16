import GainBudget
import GainFinite
import TransferTop
import TransferSizes
import TransferUnroll

/-! An error budget linear in the requested number of bits of precision
when that number is at most the logarithmic size bound h. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewBridge
variable {ι : Type} [DecidableEq ι] [Fintype ι] {d L n k s : ℕ} {R f : Fn ι}

theorem accurate_formula (hs : 1 ≤ s) (hsl : s ≤ L) (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hk : width d L ≤ k) (hj : 2^32*width d L*s ≤ k-width d L+1)
    (htk : (64*cost*harm (2*width d L))^2 * width d L ≤ (1/128:ℝ)^2 * k)
    (hr : Sample (2*k+width d L) R)
    (hf : Form (d+1) n f) (hn : (n:ℝ) ≤ Real.exp L) :
    |(∑ x, R x * f x) - ∑ x, Q ι x * f x| ≤ 12*((1/2:ℝ)^s / 32) + 4 * Real.exp (-198*(L:ℝ)) := by
  have hT := fair_sample ι (2*k+width d L)
  rcases form_root hf with hz | ⟨l,hlen,hform,hroot⟩
  · simp only [hz,mul_zero,sum_const_zero,sub_zero,abs_zero]
    positivity
  rw [← complement R (Q ι) f hr.total hT.total]
  have flip (x) : 1 - f x = 1 ↔ f x = 0 := by
    constructor <;> intro he <;> linarith
  by_cases empty : l = []
  · have one (x) : f x = 1 := (hf.bit x).resolve_left (by simp [hroot,empty])
    simp only [one,sub_self,mul_zero,sum_const_zero,abs_zero]
    positivity
  letI : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr empty⟩⟩
  let u (i : Fin l.length) := l.get i
  have count : (Fintype.card (Fin l.length):ℝ) ≤ Real.exp L := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hlen).trans hn
  have forms (i : Fin l.length) : ∃ m : ℕ, (m:ℝ) ≤ Real.exp L ∧ Form d m (u i) := by
    obtain ⟨m,hm,hf'⟩ := hform _ (List.get_mem l i)
    exact ⟨m,(Nat.cast_le.mpr hm).trans hn,hf'⟩
  have hit (x) : 1 - f x = 1 ↔ ∃ i, u i x = 1 := by
    rw [flip,hroot]
    constructor
    · rintro ⟨g,hg,hgx⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
      exact ⟨i,hgx⟩
    · rintro ⟨i,hx⟩
      exact ⟨u i,List.get_mem l i,hx⟩
  have boolean (x) : 1-f x = 0 ∨ 1-f x = 1 := by
    rcases hf.bit x with h|h <;> simp [h]
  obtain ⟨a,hfam,hfirst⟩ := first_family (f := fun x => 1-f x) (u := u) hd hl hd' count forms boolean hit
  exact gain_transfer hs hsl (width_ge d L) hk hj htk hr hfam hfirst
    (form_ready hd hl hd' hr forms) (form_ready hd hl hd' hT forms)

#print axioms accurate_formula
end
end CircuitTransfer

namespace AC
open Finset Witness CircuitTransfer

private theorem combine (a b c d t u e : ℝ)
    (h₁ : |a - b| ≤ t) (h₂ : |d - c| ≤ t) (h₃ : |b - c| ≤ u)
    (h : 2*t + u ≤ e) : |a - d| ≤ e := by
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  obtain ⟨il,iu⟩ := abs_le.mp h₂
  obtain ⟨jl,ju⟩ := abs_le.mp h₃
  apply abs_le.mpr
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem accurate_independence : AccurateIndependence := by
  intro ι _ _ M d h l hM hm hd hl hlh P F hp ht hmom hc
  obtain ⟨g,b,hg,rfl⟩ := hc
  obtain ⟨ct,cs,dl,nl,fit⟩ := size_fit hm hd hl hlh
  let J := 2*sharpCutoff d h l + AC.width d h
  have sr : Sample J P := ⟨hp, ht, hmom⟩
  have sq := fair_sample ι J
  have w : scale d h ≤ AC.width d h := width_ge d (scale d h)
  have sub : cut d h ≤ 2*J :=
    ((cs.trans w).trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨n,f,nf,form,err⟩ := unroll hg ct hM
  have errP := err P hp (match_down sr.moments sub)
  have errQ := err (Q ι) sq.nn (match_down sq.moments sub)
  have size : (n:ℝ) ≤ Real.exp (scale d h) := (Nat.cast_le.mpr nf).trans nl
  have hlL : l ≤ scale d h :=
    hlh.trans (Nat.le_mul_of_pos_left h (by positivity : 0 < 16*(d+1)))
  obtain ⟨hk,hj,htk⟩ := gain_budget hd hl hlh
  have core := accurate_formula (d := d) (L := scale d h) (k := sharpCutoff d h l)
    hl hlL hd (ct.trans cs) dl hk hj htk sr form size
  have fair_eq : ((1/2:ℝ)^(Fintype.card ι)) = fair ι := by simp [fair]
  rw [fair_eq]
  rw [mul_assoc 2 (((M:ℝ)+1)^(d+1))] at fit
  have goal := combine _ _ _ _ _ _ _ errP errQ core fit
  cases b
  · exact goal
  · change |(∑ x, P x * (1-g x)) - ∑ x, Q ι x * (1-g x)| ≤ _
    rw [CircuitTransfer.complement P (Q ι) g ht sq.total]
    exact goal

#print axioms accurate_independence
end AC
