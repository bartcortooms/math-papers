import ExpectedAC
import DLMarginal
import DLGram
import Mathlib.Tactic.LinearCombination

namespace Boundary
open Finset
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ} {k : ℕ} {P : Cube n → ℝ}

theorem Form.range (G : Form n) (x : Cube n) : G.eval x = 0 ∨ G.eval x = 1 := by
  induction G with
  | one => exact Or.inr rfl
  | var i => simp only [eval]; split <;> simp
  | neg G h => rcases h with h | h <;> simp [eval,h]
  | both F G h g => rcases h with h | h <;> simp [eval,h,g]

theorem Form.depthOpen (G : Form n) : G.depth true ≤ G.depth false := by
  cases G <;> simp [depth]

def level (i : Fin n) (k : ℕ) :=
  (univ : Finset (Finset (Fin n))).filter fun S => S.card = k ∧ i ∉ S

def strip (p : Fin n → ℝ) (i : Fin n) (k : ℕ) (g : Cube n → ℝ) (x : Cube n) :=
  ∑ S ∈ level i k, fourier p g S * character p S x

theorem toLocal (hP : Matches p P (2*k)) : DL.Local P p (2*k) := by
  apply DL.local_of_patterns
  intro s hs v
  refine Eq.trans ?_ (hP s hs v)
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i ∈ s, x i = v i <;> simp [h]

theorem strip_sq (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hP : Matches p P (2*k)) (i : Fin n) (G : Form n) :
    (∑ x, P x * (strip p i k G.eval x)^2) ≤
      ∑ S : Finset (Fin n), if S.card = k then (fourier p G.eval S)^2 else 0 := by
  let z := fun S : ↥(level i k) => character p S.val
  let a := fun S : ↥(level i k) => fourier p G.eval S.val
  have eq : strip p i k G.eval = DLBessel.expand z a := by
    funext x
    unfold strip
    rw [← sum_attach]
    rfl
  have gram (S T : ↥(level i k)) :
      DLBessel.pair P (z S) (z T) = if S = T then 1 else 0 := by
    have size : S.val.card + T.val.card ≤ 2*k := by
      rw [(mem_filter.mp S.property).2.1,(mem_filter.mp T.property).2.1,two_mul]
    have h := DL.local_orthogonal P p _ (toLocal hP)
      (fun i => DL.xi (p i)) (fun i => DL.xi_center _) (fun i => DL.xi_var _ (hp i))
      S.val T.val size
    simpa only [Subtype.val_inj] using h
  have h := DLBessel.moment P z (fun _ => 1) a gram
  rw [eq]
  calc
    _ = ∑ S ∈ level i k, (fourier p G.eval S)^2 := by
      conv_rhs => rw [← sum_attach]
      simpa only [DLBessel.pair, a, one_mul, sq] using h
    _ ≤ _ := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro S hs
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩

theorem mean_approx (hp : ∀ i, 0 < p i ∧ p i < 1) (hP : Matches p P (2*k))
    (f : Cube n → ℝ) :
    (∑ x, P x * approx p k f x) = ∑ x, mass p x * f x := by
  have loc := toLocal hP
  have ht := DL.local_total _ _ _ loc
  simp only [approx, mul_sum]
  rw [sum_comm, sum_eq_single (∅ : Finset (Fin n))]
  · simp [fourier, character, ← sum_mul, ht]
  · intro S _ hs
    by_cases h : S.card ≤ k
    · simp only [if_pos h, mul_left_comm (P _) (fourier _ _ _), ← mul_sum]
      have hzero : (∑ x, P x * character p S x) = 0 := by
        simpa only [DL.fc, one_mul] using DL.local_mean _ _ _ hp loc S
          (by omega) (nonempty_iff_ne_empty.mpr hs)
      rw [hzero, mul_zero]
    · simp [h]
  · simp

theorem approx_one (hp : ∀ i, 0 < p i ∧ p i < 1) (k : ℕ) (x : Cube n) :
    approx p k (fun _ => 1) x = 1 := by
  unfold approx
  rw [sum_eq_single (∅ : Finset (Fin n))]
  · have ht : ∑ x, mass p x = 1 := DL.local_total _ p 0 (DL.law_local p 0)
    simp [fourier, character, ht]
  · intro S _ hs
    have hz : fourier p (fun _ => 1) S = 0 := DL.local_mean _ _ _ hp
      (DL.law_local p S.card) S le_rfl (nonempty_iff_ne_empty.mpr hs)
    simp [hz]
  · simp

end
end Boundary
