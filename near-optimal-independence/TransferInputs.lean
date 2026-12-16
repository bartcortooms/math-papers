import TransferApprox
import TransferScale
import TransferJoint
import TransferFinite

/-! Discharge all three inputs of the simultaneous derivative theorem
for unrolled formulas with a bound on total literal occurrences. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewBridge
variable {ι : Type} [DecidableEq ι] [Fintype ι] {d L n : ℕ} {P f : Fn ι}

private theorem budget_error (hl : 1 ≤ L) (hn : (n:ℝ) ≤ Real.exp (2*L)) :
    (n:ℝ)^2 * (4 * (2 * Real.exp (-800*(L:ℝ)))) ≤ Real.exp (-200*(L:ℝ))^2 := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (by positivity : 0 ≤ 4 * (2 * Real.exp (-800*(L:ℝ))))).trans ?_
  have h8 : 8 ≤ Real.exp (8:ℝ) := by linarith [Real.add_one_le_exp (8:ℝ)]
  calc
    _ = 8 * (Real.exp (2*(L:ℝ))^2 * Real.exp (-800*(L:ℝ))) := by ring
    _ ≤ Real.exp 8 * (Real.exp (2*(L:ℝ))^2 * Real.exp (-800*(L:ℝ))) :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        Real.exp_le_exp]
      push_cast
      linarith

theorem form_error (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hm : Match P (2*width d L)) (hp : ∀ x, 0 ≤ P x)
    (hf : Form d n f) (hn : (n:ℝ) ≤ Real.exp (2*L)) :
    (∑ x, P x * (trunc (width d L) f x - f x)^2) ≤ Real.exp (-200*(L:ℝ))^2 := by
  apply le_trans _ (budget_error hl hn)
  apply form_approx hd hf le_rfl hm hp (by positivity)
  intro m g hg hmn
  exact form_level hd hl hd' ((Nat.cast_le.mpr hmn).trans hn) hg

theorem form_approx_all (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hm : Match P (2*width d L)) (hp : ∀ x, 0 ≤ P x)
    (hf : Form d n f) (hn : (n:ℝ) ≤ Real.exp (2*L)) :
    Approx P f (trunc (width d L) f) L := by
  apply approx_trunc
  intro v
  exact form_error hd hl hd' hm hp (hf.shifted v) hn


variable {I : Type} [Fintype I] {u : I → Fn ι} {k : ℕ}

omit [Fintype I] in
theorem form_ready (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (sp : Sample (2*k+width d L) P)
    (hu : ∀ i, ∃ m : ℕ, (m:ℝ) ≤ Real.exp L ∧ Form d m (u i)) :
    Ready L (width d L) P u (fun i => trunc (width d L) (u i)) := by
  have hm : Match P (2*width d L) := match_down sp.moments (by omega)
  constructor
  · intro i
    obtain ⟨m, hm', form⟩ := hu i
    exact form_approx_all hd hl hd' hm sp.nn form
      (hm'.trans (Real.exp_le_exp.mpr (show (L:ℝ) ≤ 2*L by linarith [Nat.cast_nonneg (α:=ℝ) L])))
  · intro i
    obtain ⟨m, hm', form⟩ := hu i
    exact form_joint hd hl form hm' hm sp.nn sp.total
      (fun {_ _} hg hs => form_error hd hl hd' hm sp.nn hg hs)

variable [Nonempty I]
theorem form_family (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hI : (Fintype.card I : ℝ) ≤ Real.exp L)
    (hu : ∀ i, ∃ m : ℕ, (m:ℝ) ≤ Real.exp L ∧ Form d m (u i))
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (hit : ∀ x, f x = 1 ↔ ∃ i, u i x = 1) :
    ∃ a : I → Fn ι, Family L (width d L) f a u (fun i => trunc (width d L) (u i)) := by
  classical
  have chooseOne (x : Bits ι) : ∃ i, f x = 1 → u i x = 1 := by
    by_cases h : f x = 1
    · obtain ⟨i,hi⟩ := (hit x).mp h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary I, fun e => (h e).elim⟩
  let sel (x : Bits ι) := (chooseOne x).choose
  let a (i : I) (x : Bits ι) := if sel x = i then f x else 0
  have bit (i : I) := (hu i).choose_spec.2.bit
  have widen : Real.exp L ≤ Real.exp (2*L) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L])
  refine ⟨a, hI.trans widen, hf, bit, ?_, ?_, ?_, ?_, ?_, fun _ => low_trunc _ _, ?_⟩
  · intro i x
    unfold a
    split
    · exact hf x
    · simp
  · intro x i j hi hj
    have e (k) (e : a k x = 1) : sel x = k := by
      by_contra hn
      simp [a,hn] at e
    exact (e i hi).symm.trans (e j hj)
  · intro x
    simp [a]
  · intro i x
    by_cases h : sel x = i
    · subst i
      rcases hf x with h0|h1
      · simp [a,h0]
      · have hv : u (sel x) x = 1 := (chooseOne x).choose_spec h1
        rw [hv, mul_one]
    · simp [a,h]
  · intro i x
    rcases bit i x with h0|h1
    · simp [h0]
    · rw [(hit x).mpr ⟨i,h1⟩, sub_self, mul_zero]
  · intro i
    obtain ⟨m,h,form⟩ := hu i
    exact form_restricted hd hl hd' (h.trans widen) form

#print axioms form_family
#print axioms form_ready
end
end CircuitTransfer
