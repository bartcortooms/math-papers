import TransferInputs
import TransferRoot

/-! No family or selector is required as an input to the formula theorem. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness ReviewBridge
variable {ι : Type} [DecidableEq ι] [Fintype ι] {d L n k : ℕ} {R T f : Fn ι} {θ : ℝ}

theorem complement (R T f : Fn ι) (hr : ∑ x, R x = 1) (ht : ∑ x, T x = 1) :
    |(∑ x, R x * (1-f x)) - ∑ x, T x * (1-f x)| =
      |(∑ x, R x * f x) - ∑ x, T x * f x| := by
  simp only [mul_sub, mul_one, sum_sub_distrib, hr, ht]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

theorem formula (hd : 1 ≤ d) (hl : 1 ≤ L) (hd' : (d:ℝ) ≤ Real.exp L)
    (hk : width d L ≤ k) (ht : 0 ≤ θ) (hu : θ ≤ 1/2)
    (htk : (64*cost*harm (2*width d L))^2 * width d L ≤ θ^2 * k)
    (hr : Sample (2*k+width d L) R) (hT : Sample (2*k+width d L) T)
    (hf : Form (d+1) n f) (hn : (n:ℝ) ≤ Real.exp L) :
    |(∑ x, R x * f x) - ∑ x, T x * f x| ≤ 12*θ + 4 * Real.exp (-198*(L:ℝ)) := by
  rcases form_root hf with hz | ⟨l,hlen,hform,hroot⟩
  · simp only [hz,mul_zero,sum_const_zero,sub_zero,abs_zero]
    positivity
  rw [← complement R T f hr.total hT.total]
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
  obtain ⟨a,hfam⟩ := form_family (f := fun x => 1-f x) (u := u) hd hl hd' count forms boolean hit
  exact finite_transfer hl (width_ge d L) hk ht hu htk hr hT hfam
    (form_ready hd hl hd' hr forms) (form_ready hd hl hd' hT forms)

#print axioms formula
end
end CircuitTransfer
