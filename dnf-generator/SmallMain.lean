import SmallKernel
import SmallEnvelope
import SmallTree
import SmallClip
import DLTail
import DLCutoff

/-! Local small parity bias fools all bounded winner labels.
The restriction and soft-clipping estimates enter on opposite sides. -/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

def biasCost (w d : ℕ) (t : ℝ) :=
  Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w)) +
    overhead w (2*d+2*w) t * (2 * (128*(w:ℝ))^(2*d+2*w))

private theorem side (R : Rules α m w) (hw : 1 ≤ w) (d : ℕ)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (P : Bits α → ℝ)
    (hn : ∀ x, 0 ≤ P x) (hm : ∑ x, P x = 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : biasAt P (2*d+2*w) t)
    (b c : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1) (hc : ∀ j, |c j| ≤ 1)
    (hor : b = (fun _ => 1) ∨ c = (fun _ => 1))
    (φ : ℕ → ℝ) (hl : ∀ j, j ≤ d → φ j = 1) (hh : ∀ j, 2*d < j → φ j = 0)
    (hf : ∀ h, h ≤ 2*w → ∀ j, |diff φ h j| ≤ (2*harm (2*w)/d)^h * (h.factorial : ℝ)) :
    |(∑ S, atom P (law fair) fair (fun x => R.vars (R.win x))
         (fun x => b (R.win x)) (fun y => c (R.win y)) φ S)
        - (∑ x, P x * b (R.win x)) * (∑ y, law fair y * c (R.win y))| ≤
      biasCost w d t := by
  let T := fun x => R.vars (R.win x)
  have fairOk (i : α) : 0 < fair i ∧ fair i < 1 := by norm_num [fair]
  have hT (x : Bits α) : (T x).card ≤ w := R.width _
  obtain ⟨a,ha,ha',ha0⟩ := clip_budget P T (fun x => b (R.win x)) d _ w t ht hn hm hp
    hT (fun x => hb _)
  obtain ⟨L, hL, hM⟩ := switching R hw fair fairOk
  have hq := second_budget R hw fair fairOk c hc d (2*d+2*w) L hL hM
  have e (B S : Finset α) :
      |fc (law fair) fair (masked T (fun x => c (R.win x)) B) S| ≤ envelope R S := by
    apply envelope_label R (fun j => if B ⊆ R.vars j then c j else 0) _ S
    intro j
    dsimp only
    split
    · exact hc j
    · simp
  have z (S : Finset α) (he : S.Nonempty) (hs : S.card ≤ 2*d+2*w) :
      a ∅ S * fc (law fair) fair (fun x => c (R.win x)) S = 0 := by
    rcases hor with h|h
    · rw [mul_eq_zero]
      left
      apply ha0 S he hs
      right
      rw [h]
      exact (hp S he (by omega)).trans (by nlinarith)
    · rw [h, local_mean _ _ _ fairOk (law_local fair (2*d+2*w)) S hs he, mul_zero]
  have step := clipped_residual P (law fair) T (fun x => b (R.win x))
    (fun x => c (R.win x)) w d _ t hw hd (by positivity) ht hT a (envelope R)
    ha hq ha' e z φ hl hh hf
  exact step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (envelope_bound R hw _ (tree_l1 R hw)) (by unfold overhead; positivity)))

theorem first_bias (R : Rules α m w) (hw : 1 ≤ w) (d : ℕ)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (P : Bits α → ℝ)
    (hn : ∀ x, 0 ≤ P x) (hm : ∑ x, P x = 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : biasAt P (2*d+2*w) t)
    (b : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1) :
    |(∑ x, P x * b (R.win x)) - ∑ x, law fair x * b (R.win x)| ≤ 2 * biasCost w d t := by
  obtain ⟨φ,hl,hh,hf⟩ := cutoff_exists w d hw hd
  have l := side R hw d hd P hn hm t ht ht1 hp b (fun _ => 1) hb (by simp)
    (Or.inr rfl) φ hl hh hf
  have r := side R hw d hd P hn hm t ht ht1 hp (fun _ => 1) b (by simp) hb
    (Or.inl rfl) φ hl hh hf
  have hq : (∑ x : Bits α, law fair x) = 1 := local_total _ _ _ (law_local _ 0)
  simp only [mul_one, hq, hm, one_mul] at l r
  have eq := transport R P (law fair) fair (by intro i; norm_num [fair]) b φ
  rw [eq, abs_sub_comm] at l
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add l r)

#print axioms first_bias
end
end DL
