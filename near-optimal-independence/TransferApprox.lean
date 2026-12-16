import TransferForm
import TransferLaw

/-!
Truncation for a conjunction with signed subformulas. The sibling factors
on the right form a context that remains in the same class. Bounding each
literal commutator in that context controls the whole polynomial error.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewBridge ReviewMask
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem trunc_one (W : ℕ) (x : Bits ι) : trunc W (fun _ => 1) x = 1 := by
  have cn (S : Finset ι) : hat (fun _ => 1) S = if S = ∅ then 1 else 0 := by
    simpa [Q, hat] using moment (match_Q ι S.card) S le_rfl
  unfold trunc walsh
  rw [sum_eq_single_of_mem (∅ : Finset ι) (mem_univ _)]
  · simp [cn, chi]
  · intro S _ hs
    simp [cn, hs]

private def defect (W : ℕ) (f b : Fn ι) (x : Bits ι) : ℝ :=
  f x * trunc W b x - trunc W (fun y => f y * b y) x

private theorem defect_mul (W : ℕ) (f g b : Fn ι) (x : Bits ι) :
    defect W (fun y => f y * g y) b x =
      defect W f (fun y => g y * b y) x + f x * defect W g b x := by
  simp only [defect, mul_assoc]
  ring

private theorem defect_dual_sq (W : ℕ) (s : Bool) (f b : Fn ι) (x : Bits ι) :
    (defect W (dual s f) b x)^2 = (defect W f b x)^2 := by
  cases s
  · rfl
  · have sub : trunc W (fun y => (1 - f y) * b y) x =
        trunc W b x - trunc W (fun y => f y * b y) x := by
      unfold trunc walsh
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      by_cases hs : S.card ≤ W
      · simp only [if_pos hs, hat, sub_mul, one_mul, mul_sub, sum_sub_distrib]
      · simp [hs]
    simp only [defect, dual, if_true, sub]
    ring

/- Cauchy–Schwarz controls the cross term without dividing by the size of
either subformula, so empty conjunctions need no separate convention. -/
private theorem square_add {P : Fn ι} (hP : ∀ x, 0 ≤ P x) {C : ℝ} (hc : 0 ≤ C)
    {u v : ℕ} (a b : Fn ι)
    (ha : (∑ x, P x * (a x)^2) ≤ (u:ℝ)^2 * C)
    (hb : (∑ x, P x * (b x)^2) ≤ (v:ℝ)^2 * C) :
    (∑ x, P x * (a x + b x)^2) ≤ ((u+v:ℕ):ℝ)^2 * C := by
  have cross : (∑ x, P x * a x * b x) ≤ (u:ℝ) * v * C := by
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun x => P x * a x * b x) (f := fun x => P x * (a x)^2)
      (g := fun x => P x * (b x)^2)
      (fun x _ => mul_nonneg (hP x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hP x) (sq_nonneg _)) (fun _ _ => by ring)
    apply le_of_sq_le_sq _ (by positivity)
    apply cs.trans
    apply (mul_le_mul ha hb
      (sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)) (by positivity)).trans_eq
    ring
  have expand : (∑ x, P x * (a x + b x)^2) =
      (∑ x, P x * (a x)^2) + (∑ x, P x * (b x)^2) + 2 * ∑ x, P x * a x * b x := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [expand, Nat.cast_add]
  linarith only [ha, hb, cross]

private theorem context_bound {d N W : ℕ} {P : Fn ι} {E : ℝ}
    (hd : 1 ≤ d) (hm : Match P (2*W)) (hP : ∀ x, 0 ≤ P x) (he : 0 ≤ E)
    (tail : ∀ {m : ℕ} {g : Fn ι}, Form d m g → m ≤ N →
      (∑ S : Finset ι, if S.card = W then (hat g S)^2 else 0) ≤ E)
    {e n : ℕ} {f : Fn ι} (hf : Form e n f) (hle : e ≤ d)
    {m : ℕ} {b : Fn ι} (hb : Form d m b) (hsize : n+m ≤ N) :
    (∑ x, P x * (defect W f b x)^2) ≤ (n:ℝ)^2 * (4*E) := by
  induction hf generalizing m b with
  | one e => simp [defect]
  | lit e i v =>
    have hl : Form d 1 (literal i v) := .lit d i v
    apply (literal_boundary hm hP i v b).trans
    have hb' := tail hb (by omega)
    have hp := tail (hl.append hb hd) hsize
    rw [Nat.cast_one, one_pow, one_mul]
    linarith only [hb', hp]
  | @cons e u t g h s hg hh ig ih =>
    have left := ig (by omega) ((hh.lift hle).append hb hd) (by omega)
    have right := ih hle hb (by omega)
    simp_rw [defect_mul]
    apply square_add hP (show 0 ≤ 4 * E by positivity)
      (defect W (dual s g) (fun y => h y * b y)) (fun x => dual s g x * defect W h b x)
    · simp_rw [defect_dual_sq]
      exact left
    · apply le_trans _ right
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hP x)
      have bit : dual s g x = 0 ∨ dual s g x = 1 := by
        cases s <;> rcases hg.bit x with hx | hx <;> simp [dual, hx]
      rcases bit with hz | ho
      · simp [hz, sq_nonneg]
      · simp [ho]

/-- A degree-W level bound uniform over contexts gives a squared
truncation error of at most 4n²E under every matching nonnegative law. -/
theorem form_approx {d n N W : ℕ} {P f : Fn ι} {E : ℝ}
    (hd : 1 ≤ d) (hf : Form d n f) (hn : n ≤ N)
    (hm : Match P (2*W)) (hP : ∀ x, 0 ≤ P x) (he : 0 ≤ E)
    (tail : ∀ {m : ℕ} {g : Fn ι}, Form d m g → m ≤ N →
      (∑ S : Finset ι, if S.card = W then (hat g S)^2 else 0) ≤ E) :
    (∑ x, P x * (trunc W f x - f x)^2) ≤ (n:ℝ)^2 * (4*E) := by
  apply le_trans _ (context_bound hd hm hP he tail hf le_rfl (.one d) hn)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  simp only [defect, trunc_one, mul_one]
  ring

#print axioms form_approx

end
end CircuitTransfer
