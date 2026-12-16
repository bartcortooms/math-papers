import GainDefs
import TransferSpectral
import TransferLaw

/-! A single restriction estimate controls all high levels together.
At the identity shift the selected child is exactly the hit indicator. -/
namespace CircuitTransfer
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

private theorem tail_mass {j D : ℕ} {q : ℝ} (f : Fn ι)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hm : 4*((D:ℝ)+1) ≤ q*j) :
    tailSq j f ≤ 2 * risk f D q := by
  have half : tailSq j f * (1/2) ≤ risk f D q := by
    rw [tailSq,upperSets,sum_filter,sum_mul]
    apply le_trans _ (restriction_mass f hf D hq hu)
    apply sum_le_sum
    intro S _
    by_cases large : j ≤ S.card
    · rw [if_pos large]
      have size : 4*((D:ℝ)+1) ≤ q*S.card :=
        hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) hq)
      exact mul_le_mul_of_nonneg_left (mask_half S D hq hu size) (sq_nonneg _)
    · rw [if_neg large,zero_mul]
      apply mul_nonneg (sq_nonneg _)
      apply sum_nonneg
      intro T _
      split
      · exact mask_nn hq hu T
      · exact le_rfl
  linarith only [half]

private theorem tail_loss {l L : ℕ} (hl : 1 ≤ l) (hlL : l ≤ L) :
    2 * (2*Real.exp (-198*(L:ℝ)) + 2*(1/2:ℝ)^(1024*l)) ≤
      Real.exp (-192*(l:ℝ)) := by
  have ll : (1:ℝ) ≤ l := by exact_mod_cast hl
  have large : Real.exp (-198*(L:ℝ)) ≤ Real.exp (-198*(l:ℝ)) := by
    rw [Real.exp_le_exp]
    linarith only [show (l:ℝ) ≤ L by exact_mod_cast hlL]
  have small : (1/2:ℝ)^(1024*l) ≤ Real.exp (-198*(l:ℝ)) := by
    have half : (1/2:ℝ) ≤ Real.exp (-1/2) := by linarith only [Real.add_one_le_exp (-1/2)]
    refine (pow_le_pow_left₀ (by norm_num) half _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [ll]
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^3 * Real.exp (-198*(l:ℝ)) := by linarith only [large,small]
    _ ≤ (Real.exp 1)^3 * Real.exp (-198*(l:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) two _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [ll]

theorem chosen_gain [Nonempty I] {L W j l : ℕ} {F : Fn ι} {pick f p : I → Fn ι}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hw : L ≤ W) (hj : 2^32*W*l ≤ j)
    (fam : Family L W F pick f p)
    (hr : ∀ v, risk (chosen pick f v) (1024*l) (1/(524288*(W:ℝ))) ≤
      2*Real.exp (-198*(L:ℝ)) + 2*(1/2:ℝ)^(1024*l)) : Gain j l pick f := by
  intro v
  have bit (x : Bits ι) : chosen pick f v x = 0 ∨ chosen pick f v x = 1 := by
    by_cases hit : ∃ i, pick i x = 1
    · obtain ⟨i,hi⟩ := hit
      have zero (r : I) (ne : r ≠ i) : pick r x = 0 :=
        (fam.bit r x).resolve_right (fun hr => ne (fam.unique x r i hr hi))
      rw [chosen,sum_eq_single_of_mem i (mem_univ i)
        (fun r _ ne => by rw [zero r ne,zero_mul]),hi,one_mul]
      exact fam.child i _
    · have zero (i : I) : pick i x = 0 :=
        (fam.bit i x).resolve_right (fun hi => hit ⟨i,hi⟩)
      exact Or.inl (by simp [chosen,zero])
  have ll : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ww : (1:ℝ) ≤ W := by exact_mod_cast (hl.trans (hlL.trans hw))
  have den : 0 < 524288*(W:ℝ) := by linarith only [ww]
  have hu : 1/(524288*(W:ℝ)) ≤ 1 := (div_le_one den).mpr (by linarith only [ww])
  have hm : 4*(((1024*l:ℕ):ℝ)+1) ≤ 1/(524288*(W:ℝ))*j := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ den]
    have size : (2:ℝ)^32 * W * l ≤ j := by exact_mod_cast hj
    push_cast
    linarith only [size, mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) W),
      Nat.cast_nonneg (α := ℝ) W]
  exact (tail_mass _ bit (by positivity) hu hm).trans
    ((mul_le_mul_of_nonneg_left (hr v) (by norm_num)).trans (tail_loss hl hlL))

theorem miss_gain [Nonempty I] {L W j l : ℕ} {F : Fn ι} {pick f p : I → Fn ι}
    (hj : 1 ≤ j) (fam : Family L W F pick f p) (hg : Gain j l pick f) :
    tailSq j (fun x => 1-F x) ≤ Real.exp (-192*(l:ℝ)) := by
  have hit : chosen pick f (fun _ => true) = F := by
    have pos (x : Bits ι) : shift x (fun _ => true) = x := by
      funext i
      simp [shift]
    funext x
    simp only [chosen,pos,fam.hit,fam.partition]
  have h := hg (fun _ => true)
  rw [hit] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro S hs
  have ne : S ≠ ∅ :=
    nonempty_iff_ne_empty.mp (card_pos.mp (hj.trans (mem_filter.mp hs).2))
  have cn : (∑ x, fair ι * chi S x) = 0 := by
    simpa [Q,ne] using moment (match_Q ι S.card) S le_rfl
  simp only [hat,mul_sub,mul_one,sub_mul,sum_sub_distrib,cn,zero_sub,neg_sq]

#print axioms chosen_gain
#print axioms miss_gain
end CircuitTransfer
