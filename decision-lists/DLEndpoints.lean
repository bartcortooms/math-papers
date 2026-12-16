import DLGram
import Mathlib.Topology.Order.DenselyOrdered

/-! Resampling each coordinate at a small positive rate makes every
marginal nondegenerate. It preserves product structure on all sufficiently
small projections, so a uniform estimate on interior biases extends by
continuity to deterministic coordinates. -/
namespace DL
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

namespace Resample

def bias (t q : ℝ) : ℝ := (1-t)*q + t/2

def apply (t : ℝ) (P : Bits α → ℝ) (y : Bits α) : ℝ :=
  ∑ x, P x * law (fun i => bias t (bit (x i))) y

theorem interior (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) :
    0 < bias t q ∧ bias t q < 1 := by
  have hc := sub_nonneg.mpr ht.2.le
  unfold bias
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc hq.1) (half_pos ht.1)
  · linarith only [ht.1, mul_le_of_le_one_right hc hq.2]

theorem nonneg (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x) (y : Bits α) : 0 ≤ apply t P y := by
  refine sum_nonneg fun x _ => mul_nonneg (hn _) (law_nonneg _ ?_ _)
  intro i
  exact interior t ht (bit (x i)) (by cases x i <;> norm_num [bit])

theorem preserves (t : ℝ) (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ)
    (hP : Local P p k) : Local (apply t P) (fun i => bias t (p i)) k := by
  intro s hs u
  let v (i : α) (b : Bool) :=
    (1-bias t (bit b))*u i false + bias t (bit b)*u i true
  have one (x : Bits α) :
      (∑ y, P x * law (fun i => bias t (bit (x i))) y * ∏ i ∈ s, u i (y i)) =
        P x * ∏ i ∈ s, v i (x i) := by
    simp only [mul_assoc, ← mul_sum]
    rw [law_local _ k s hs u]
  simp only [apply, sum_mul]
  rw [sum_comm]
  simp only [one]
  rw [hP s hs v]
  apply prod_congr rfl
  intro i _
  norm_num [v, bit, bias]
  ring

theorem identity (P : Bits α → ℝ) : apply 0 P = P := by
  have hx (x y : Bits α) : law (fun i => bias 0 (bit (x i))) y = if x = y then 1 else 0 := by
    split
    next he =>
      subst y
      apply prod_eq_one
      intro i _
      cases ha : x i <;> norm_num [ha, bm, bias, bit]
    next hne =>
      have : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hne (funext h)
      obtain ⟨i, hi⟩ := this
      apply prod_eq_zero (mem_univ i)
      cases ha : x i <;> cases hb : y i <;> simp_all [bm, bias, bit]
  funext y
  simp [apply, hx]

omit [DecidableEq α] in
theorem continuous_law (p : α → ℝ) (y : Bits α) :
    Continuous (fun t => law (fun i => bias t (p i)) y) := by
  unfold law
  apply continuous_finset_prod
  intro i _
  unfold bm bias
  cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem continuous_apply (P : Bits α → ℝ) (y : Bits α) :
    Continuous (fun t => apply t P y) := by
  unfold apply
  exact continuous_finset_sum _ (fun x _ => continuous_const.mul (continuous_law _ _))

end Resample

theorem endpoints (k : ℕ) (f : Bits α → ℝ) (u : ℝ)
    (h : ∀ (P : Bits α → ℝ) (p : α → ℝ), (∀ i, 0 < p i ∧ p i < 1) →
      (∀ x, 0 ≤ P x) → Local P p k →
      |(∑ x, P x * f x) - ∑ x, law p x * f x| ≤ u)
    (P : Bits α → ℝ) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hn : ∀ x, 0 ≤ P x) (hP : Local P p k) :
    |(∑ x, P x * f x) - ∑ x, law p x * f x| ≤ u := by
  let F (t : ℝ) := |(∑ x, Resample.apply t P x * f x) -
    ∑ x, law (fun i => Resample.bias t (p i)) x * f x|
  have hc : Continuous F := by
    apply Continuous.abs
    apply Continuous.sub
    · exact continuous_finset_sum _ (fun x _ =>
        (Resample.continuous_apply P x).mul continuous_const)
    · exact continuous_finset_sum _ (fun x _ =>
        (Resample.continuous_law p x).mul continuous_const)
  have bound : Set.Ioo (0:ℝ) 1 ⊆ {t | F t ≤ u} := by
    intro t ht
    exact h _ _ (fun i => Resample.interior t ht _ (hp i)) (Resample.nonneg t ht P hn)
      (Resample.preserves t P p k hP)
  have closed := closure_minimal bound (isClosed_le hc continuous_const)
  have h0 : F 0 ≤ u := closed (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  simpa [F, Resample.identity, Resample.bias] using h0

end
end DL
