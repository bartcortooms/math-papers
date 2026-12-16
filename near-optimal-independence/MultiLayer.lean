import MultiDefs

/-! Removing the lowest conjunction layer. The size is a budget on
terminal occurrences. A new bottom atom may inherit several occurrences
from the whole subformula it replaces. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type}

/-- At depth zero either output of an atom has a short certificate.
This lets a parent use the atom with either polarity. Constants have no
terminal cost and may be placed at any depth. -/
inductive Layer (w : ℕ) : ℕ → ℕ → Fn ι → Prop where
  | const (d : ℕ) {f : Fn ι} (bit : ∀ x, f x = 0 ∨ f x = 1)
      (same : ∀ x y, f x = f y) : Layer w d 0 f
  | atom {n : ℕ} {f : Fn ι} (hw : 1 ≤ w) (hn : 1 ≤ n)
      (bit : ∀ x, f x = 0 ∨ f x = 1) (cert : ∀ b, Certificates f w b) :
      Layer w 0 n f
  | cons {d m n : ℕ} {g h : Fn ι} (b : Bool) (child : Layer w d m g)
      (rest : Layer w (d+1) n h) : Layer w (d+1) (m+n) (fun x => dual b g x * h x)

variable {w d e m n : ℕ} {f : Fn ι}

theorem Layer.bit (hf : Layer w d n f) (x : Bits ι) : f x = 0 ∨ f x = 1 := by
  induction hf with
  | const _ bit _ => exact bit x
  | atom _ _ bit _ => exact bit x
  | cons b _ _ ig ih =>
    cases b <;> rcases ig with h|h <;> rcases ih with k|k <;> simp [dual,h,k]

private theorem no_atoms (hf : Layer w d n f) (hn : n = 0) (x y : Bits ι) :
    f x = f y := by
  induction hf with
  | const _ _ same => exact same x y
  | atom => omega
  | cons _ _ _ ig ih => simp only [dual, ig (by omega), ih (by omega)]

private theorem layer_literal (d : ℕ) (i : ι) (v : Bool) : Layer 1 d 1 (literal i v) := by
  induction d with
  | zero =>
    refine .atom le_rfl le_rfl (Form.lit 0 i v).bit ?_
    intro b x hx
    refine ⟨{i}, by simp, ?_⟩
    intro y hy
    simpa only [literal, hy i (mem_singleton_self i)] using hx
  | succ d ih =>
    have one : Layer 1 (d+1) 0 (fun _ : Bits ι => 1) :=
      .const _ (fun _ => Or.inr rfl) (fun _ _ => rfl)
    simpa [dual] using Layer.cons false ih one

theorem layer_form (hf : Form d n f) : Layer 1 d n f := by
  induction hf with
  | one => exact .const _ (fun _ => Or.inr rfl) (fun _ _ => rfl)
  | lit d i v => exact layer_literal d i v
  | cons b _ _ ig ih => exact .cons b ig ih

private theorem atom_cert (hf : Layer w 0 n f) (b : ℝ) : Certificates f w b := by
  cases hf with
  | const _ _ same => exact fun x hx => ⟨∅, Nat.zero_le _, fun y _ => (same y x).trans hx⟩
  | atom _ _ _ cert => exact cert b

private theorem zero_cert (hf : Layer w e n f) (he : e = 1) : Certificates f w 0 := by
  induction hf with
  | const _ _ same => exact fun x hx => ⟨∅, Nat.zero_le _, fun y _ => (same y x).trans hx⟩
  | atom => omega
  | @cons d m n g h b child _ _ ih =>
    have hd : d = 0 := by omega
    subst d
    intro x hx
    rcases mul_eq_zero.mp hx with first | rest
    · obtain ⟨A, size, force⟩ := atom_cert child (g x) x rfl
      refine ⟨A, size, ?_⟩
      intro y hy
      change dual b g y * h y = 0
      unfold dual at first ⊢
      rw [force y hy, first, zero_mul]
    · obtain ⟨A, size, force⟩ := ih rfl x rest
      exact ⟨A, size, fun y hy => mul_eq_zero_of_right _ (force y hy)⟩

/-- A zero conjunction has a zero factor. -/
theorem layer_zero (hf : Layer w 1 n f) : HasZero f w :=
  ⟨hf.bit, zero_cert hf rfl⟩

variable [DecidableEq ι] {r : ℕ}

private def Cut (w r d n : ℕ) (f : Fn ι) : Prop :=
  ∃ l : List (Fn ι), l.length ≤ n ∧ (∀ g ∈ l, HasZero g w) ∧
    ∀ (x : Bits ι) (S : Finset ι), (∀ g ∈ l, Easy g x S r) →
      Layer r d n (specialize f x S)

/-- The entire depth-one piece becomes one atom unless it is constant
with zero terminal budget, in which case there is nothing to switch. -/
private theorem cut_one (hr : 1 ≤ r) (hf : Layer w 1 n f) : Cut w r 0 n f := by
  by_cases hn : n = 0
  · subst n
    refine ⟨[], by simp, by simp, ?_⟩
    intro x S _
    exact .const _ (fun y => hf.bit (splice x S y))
      (fun y z => no_atoms hf rfl (splice x S y) (splice x S z))
  · have pos := Nat.pos_of_ne_zero hn
    refine ⟨[f], pos, ?_, ?_⟩
    · intro g hg
      rw [List.mem_singleton.mp hg]
      exact layer_zero hf
    · intro x S ok
      exact .atom hr pos (fun y => hf.bit (splice x S y)) (easy_cert (ok f (by simp)))

private theorem cut_step (hr : 1 ≤ r) (hd : 1 ≤ d) (hf : Layer w e n f)
    (he : e = d+1) : Cut w r d n f := by
  induction hf generalizing d with
  | const _ bit same =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro x S _
    exact .const _ (fun y => bit (splice x S y))
      (fun y z => same (splice x S y) (splice x S z))
  | atom => omega
  | @cons e m n g h b child _ ig ih =>
    have eq : e = d := by omega
    subst e
    cases d with
    | zero => omega
    | succ d =>
      have cg : Cut w r d m g := by
        by_cases h0 : d = 0
        · subst d
          exact cut_one hr child
        · exact ig (by omega) rfl
      obtain ⟨l, nl, zl, gl⟩ := cg
      obtain ⟨k, nk, zk, hk⟩ := ih hd rfl
      refine ⟨l ++ k, ?_, ?_, ?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add nl nk
      · intro u hu
        exact (List.mem_append.mp hu).elim (zl u) (zk u)
      · intro x S ok
        exact Layer.cons b
          (gl x S (fun u hu => ok u (List.mem_append.mpr (Or.inl hu))))
          (hk x S (fun u hu => ok u (List.mem_append.mpr (Or.inr hu))))

/-- A single list, chosen before seeing the restriction, works at every
common leaf. The list length is bounded by the terminal budget. -/
theorem layer_cut (hr : 1 ≤ r) (hd : 1 ≤ d) (hf : Layer w (d+1) n f) :
    ∃ l : List (Fn ι), l.length ≤ n ∧ (∀ g ∈ l, HasZero g w) ∧
      ∀ (x : Bits ι) (S : Finset ι), (∀ g ∈ l, Easy g x S r) →
        Layer r d n (specialize f x S) :=
  cut_step hr hd hf rfl

#print axioms layer_form
#print axioms layer_zero
#print axioms layer_cut

end
end CircuitTransfer
