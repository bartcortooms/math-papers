import TransferForm

/-!
Flatten a conjunction at the root. Positive factors contribute their
own failure lists. A negated factor of positive size contributes itself,
while one of size zero is constant and consumes no list entry.
-/
namespace CircuitTransfer
open Witness
variable {ι : Type} {d e m n : ℕ} {f g : Fn ι}

private def RootList (d n : ℕ) (f : Fn ι) : Prop :=
  (∀ x, f x = 0) ∨ ∃ l : List (Fn ι), l.length ≤ n ∧
    (∀ g ∈ l, ∃ m ≤ n, Form d m g) ∧ (∀ x, f x = 0 ↔ ∃ g ∈ l, g x = 1)

private theorem root_mul (hf : RootList d m f) (hg : RootList d n g) :
    RootList d (m+n) (fun x => f x * g x) := by
  rcases hf with hf | ⟨l, hl, left, el⟩
  · exact Or.inl fun x => by simp [hf x]
  rcases hg with hg | ⟨r, hr, right, er⟩
  · exact Or.inl fun x => by simp [hg x]
  refine Or.inr ⟨l ++ r, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with hL | hR
    · obtain ⟨s, hs, cert⟩ := left h hL
      exact ⟨s, by omega, cert⟩
    · obtain ⟨s, hs, cert⟩ := right h hR
      exact ⟨s, by omega, cert⟩
  · intro x
    rw [mul_eq_zero, el x, er x]
    constructor
    · rintro (⟨h, hh, hx⟩ | ⟨h, hh, hx⟩)
      · exact ⟨h, List.mem_append.mpr (Or.inl hh), hx⟩
      · exact ⟨h, List.mem_append.mpr (Or.inr hh), hx⟩
    · rintro ⟨h, hh, hx⟩
      rcases List.mem_append.mp hh with hL | hR
      · exact Or.inl ⟨h, hL, hx⟩
      · exact Or.inr ⟨h, hR, hx⟩

private theorem no_leaves (hf : Form e n f) (hn : n = 0) (x y : Bits ι) :
    f x = f y := by
  induction hf with
  | one => rfl
  | lit => omega
  | cons s _ _ ig ih => simp only [dual, ig (by omega), ih (by omega)]

private theorem root_neg (hf : Form e n f) (he : e ≤ d) :
    RootList d n (dual true f) := by
  by_cases hn : n = 0
  · let z : Bits ι := fun _ => false
    have eq (x : Bits ι) := no_leaves hf hn x z
    rcases hf.bit z with hz | ho
    · refine Or.inr ⟨[], by simp, by simp, ?_⟩
      intro x
      simp [dual, eq x, hz]
    · exact Or.inl fun x => by simp [dual, eq x, ho]
  · refine Or.inr ⟨[f], by simp; omega, ?_, ?_⟩
    · intro h hh
      obtain rfl := List.mem_singleton.mp hh
      exact ⟨n, le_rfl, hf.lift he⟩
    · intro x
      simp [dual, sub_eq_zero]
      exact eq_comm

private theorem root_at_depth (hf : Form e n f) (he : e ≤ d+1) : RootList d n f := by
  induction hf with
  | one => exact Or.inr ⟨[], by simp, by simp, by simp⟩
  | lit e i v =>
    refine Or.inr ⟨[literal i (!v)], by simp, ?_, ?_⟩
    · intro h hh
      obtain rfl := List.mem_singleton.mp hh
      exact ⟨1, le_rfl, .lit d i (!v)⟩
    · intro x
      cases hx : x i <;> cases v <;> simp [literal, hx]
  | cons s hg _ ig ih =>
    apply root_mul _ (ih he)
    cases s
    · exact ig (by omega)
    · exact root_neg hg (by omega)

/-- Every nonzero formula at positive depth is the complement of an OR
of lower-depth formulas. A constant-one root gives the empty list. -/
theorem form_root {d n : ℕ} {f : Fn ι} (hf : Form (d+1) n f) :
    (∀ x, f x = 0) ∨ ∃ l : List (Fn ι), l.length ≤ n ∧
      (∀ g ∈ l, ∃ m ≤ n, Form d m g) ∧ (∀ x, f x = 0 ↔ ∃ g ∈ l, g x = 1) :=
  root_at_depth hf le_rfl

#print axioms form_root

end CircuitTransfer
