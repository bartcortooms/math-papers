import TransferBoundary

/-! A depth certificate for conjunctions. Children may be complemented.
The count N bounds terminal occurrences. At depth zero the only available
positive functions are single literals and the empty conjunction. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type}

def dual (b : Bool) (g : Fn ι) : Fn ι :=
  fun x => if b then 1 - g x else g x

inductive Form : ℕ → ℕ → Fn ι → Prop where
  | one (d : ℕ) : Form d 0 (fun _ => 1)
  | lit (d : ℕ) (i : ι) (v : Bool) : Form d 1 (literal i v)
  | cons {d m n : ℕ} {g h : Fn ι} (b : Bool) (child : Form d m g) (rest : Form (d+1) n h) :
      Form (d+1) (m+n) (fun x => dual b g x * h x)

variable {d m n : ℕ} {f g : Fn ι}
theorem Form.bit (hf : Form d n f) (x : Bits ι) : f x = 0 ∨ f x = 1 := by
  induction hf with
  | one => exact Or.inr rfl
  | lit d i v => unfold literal; split <;> simp
  | cons b hg hh ig ih =>
    cases b <;> rcases ig with h|h <;> rcases ih with k|k <;> simp [dual,h,k]

theorem Form.raise (hf : Form d n f) : Form (d+1) n f := by
  induction hf with
  | one => exact .one _
  | lit => exact .lit _ _ _
  | cons b _ _ ig ih => exact .cons b ig ih

theorem Form.lift (hf : Form d n f) {e : ℕ} (h : d ≤ e) : Form e n f := by
  induction h with
  | refl => exact hf
  | step h ih => exact ih.raise

theorem Form.append (hf : Form d n f) (hg : Form d m g) (hd : 1 ≤ d) :
    Form d (n+m) (fun x => f x * g x) := by
  induction hf with
  | one => simpa using hg
  | lit d i v =>
    cases d with
    | zero => omega
    | succ d => exact .cons false (.lit d i v) hg
  | cons b h1 h2 _ ih =>
    simp only [Nat.add_assoc, mul_assoc]
    exact .cons b h1 (ih hg hd)

theorem Form.shifted (hf : Form d n f) (v : Bits ι) :
    Form d n (fun x => f (shift x v)) := by
  induction hf with
  | one => exact .one _
  | lit d i t =>
    have eq : (fun x => literal i t (shift x v)) = literal i (t == v i) := by
      funext x
      simp only [literal, shift]
      by_cases hx : x i = true <;> by_cases hv : v i = true <;> cases t <;> simp_all
    rw [eq]
    exact .lit _ _ _
  | cons b _ _ ig ih => exact .cons b ig ih

end
end CircuitTransfer
