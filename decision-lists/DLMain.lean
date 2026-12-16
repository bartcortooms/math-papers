import DLKernel
import DLScalar
import DLPair
import DLCutoff
import DLTail
import DLSwitch
import DLEndpoints
import DLMarginal

/-! Bounded independence controls every bounded labeling of the first matching rule.
All four inputs to the last comparison are proved here: switching, the spectral
identity, the finite-difference cutoff, and the weighted marked expansion. -/
namespace DL
open Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

private theorem residual (P Q : Bits α → ℝ) (p : α → ℝ)
    (T : Bits α → Finset α) (b c : Bits α → ℝ) (w d : ℕ) (u : ℝ)
    (hw : 1 ≤ w) (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d) (hu : 0 < u)
    (hT : ∀ x, (T x).card ≤ w)
    (hb : budget P p T b d (2*d+2*w) w 1) (hc : budget Q p T c d (2*d+2*w) w u)
    (φ : ℕ → ℝ) (hl : ∀ j, j ≤ d → φ j = 1) (hh : ∀ j, 2*d < j → φ j = 0)
    (hf : ∀ h, h ≤ 2*w → ∀ j, |diff φ h j| ≤ (2*harm (2*w)/d)^h * (h.factorial : ℝ))
    (hm : ∀ S : Finset α, S.Nonempty → S.card ≤ 2*d+2*w →
      fc P p b S * fc Q p c S = 0) :
    |(∑ S, atom P Q p T b c φ S) - (∑ x, P x * b x) * (∑ y, Q y * c y)| ≤ u := by
  obtain ⟨z,hz,hz'⟩ := scalar w d hw hd
  rw [decompose P Q p T b c φ w d hT hl hh hm, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right hz' hu.le
  rw [one_mul, sum_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  exact pair_bound P Q p T b c d (2*d+2*w) w i u z hz hu hb hc φ _
    (hf i (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hi).2)))

theorem first_rule {m w : ℕ} (R : Rules α m w) (hw : 1 ≤ w) (d : ℕ)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d)
    (P : Bits α → ℝ) (p : α → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hn : ∀ x, 0 ≤ P x)
    (hP : Local P p (4*d+4*w)) (b : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1) :
    |(∑ x, P x * b (R.win x)) - ∑ x, law p x * b (R.win x)| ≤
      2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))) := by
  obtain ⟨φ,hl,hh,hf⟩ := cutoff_exists w d hw hd
  obtain ⟨L,hL,hM⟩ := switching R hw p hp
  let T := fun x => R.vars (R.win x)
  let a := fun x => b (R.win x)
  let u := Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))
  have hu : 0 < u := by unfold u; positivity
  have hT (x : Bits α) : (T x).card ≤ w := R.width _
  have pt : Local P p (2*(2*d+2*w)) := by rwa [show 2*(2*d+2*w)=4*d+4*w by ring]
  have hq := law_local p (4*d+4*w)
  have pa := first_budget P p T a d (2*d+2*w) w hp pt hn hT (fun x => hb (R.win x))
  have p1 := first_budget P p T (fun _ => 1) d (2*d+2*w) w hp pt hn hT (by simp)
  have qa := second_budget R hw p hp b hb d (2*d+2*w) L hL hM
  have q1 := second_budget R hw p hp (fun _ => 1) (by simp) d (2*d+2*w) L hL hM
  have left := residual P (law p) p T a (fun _ => 1) w d u hw hd hu hT pa q1 φ hl hh hf
    (fun S he hs => by rw [local_mean _ _ _ hp hq S (by omega) he, mul_zero])
  have right := residual P (law p) p T (fun _ => 1) a w d u hw hd hu hT p1 qa φ hl hh hf
    (fun S he hs => by rw [local_mean _ _ _ hp hP S (by omega) he, zero_mul])
  simp only [mul_one, local_total _ _ _ hq, local_total _ _ _ hP, one_mul] at left right
  have eq : (∑ S, atom P (law p) p T a (fun _ => 1) φ S) =
      ∑ S, atom P (law p) p T (fun _ => 1) a φ S := transport R P (law p) p hp b φ
  rw [eq, abs_sub_comm] at left
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add left right)

/-- Endpoint probabilities and exact joint pattern probabilities on all small sets. -/
theorem first_rule_all {m w : ℕ} (R : Rules α m w) (hw : 1 ≤ w) (d : ℕ)
    (hd : (400:ℝ)*w*(harm (2*w))^2 ≤ d)
    (P : Bits α → ℝ) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hn : ∀ x, 0 ≤ P x)
    (hP : ∀ (s : Finset α), s.card ≤ 4*d+4*w → ∀ v : Bits α,
      (∑ x, if ∀ i ∈ s, x i = v i then P x else 0) =
        ∏ i ∈ s, (if v i then p i else 1-p i))
    (b : Fin m → ℝ) (hb : ∀ j, |b j| ≤ 1) :
    |(∑ x, P x * b (R.win x)) - ∑ x, law p x * b (R.win x)| ≤
      2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))) :=
  endpoints (4*d+4*w) (fun x => b (R.win x)) _
    (fun μ q hq hμ ht => first_rule R hw d hd μ q hq hμ ht b hb)
    P p hp hn (local_of_patterns _ _ _ hP)

#print axioms first_rule
#print axioms first_rule_all
end
end DL
