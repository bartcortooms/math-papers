import TransferTop
import TransferBudget
import TransferSizes
import TransferUnroll

/-! Final comparison with the uniform law. -/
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
theorem bounded_independence : BoundedIndependence := by
  intro ι _ _ M d h l hM hm hd hl hlh P F hp ht hmom hc
  obtain ⟨g,b,hg,rfl⟩ := hc
  obtain ⟨ct,cs,dl,nl,fit⟩ := size_fit hm hd hl hlh
  let J := 2*cutoff d h l + AC.width d h
  have sr : Sample J P := ⟨hp, ht, hmom⟩
  have sq := fair_sample ι J
  have w : scale d h ≤ AC.width d h := width_ge d (scale d h)
  have sub : cut d h ≤ 2*J :=
    ((cs.trans w).trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨n,f,nf,form,err⟩ := unroll hg ct hM
  have errP := err P hp (match_down sr.moments sub)
  have errQ := err (Q ι) sq.nn (match_down sq.moments sub)
  have size : (n:ℝ) ≤ Real.exp (scale d h) := (Nat.cast_le.mpr nf).trans nl
  have theta : (1/2:ℝ)^l / 32 ≤ 1/2 := by
    have e : (1/2:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [e]
  have core := formula (d := d) (L := scale d h) (k := cutoff d h l) (θ := (1/2:ℝ)^l / 32)
    hd (ct.trans cs) dl (cutoff_ge d h l) (by positivity) theta
    (cutoff_fit (l := l) hd (hl.trans hlh)) sr sq form size
  have fair_eq : ((1/2:ℝ)^(Fintype.card ι)) = fair ι := by simp [fair]
  rw [fair_eq]
  rw [mul_assoc 2 (((M:ℝ)+1)^(d+1))] at fit
  have goal := combine _ _ _ _ _ _ _ errP errQ core fit
  cases b
  · exact goal
  · change |(∑ x, P x * (1-g x)) - ∑ x, Q ι x * (1-g x)| ≤ _
    rw [CircuitTransfer.complement P (Q ι) g ht sq.total]
    exact goal

#print axioms bounded_independence
end AC
