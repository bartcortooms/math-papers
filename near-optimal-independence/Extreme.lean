import ExpectedCircuit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For very small target error, count signed pattern terms implicitly.
Multiplication by a pattern preserves the discrepancy bound on all
patterns. Negation costs at most a factor two, and products compose. -/
namespace AC
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Extreme

private def Tested (w : Func ι) (A : ℝ) : Prop :=
  ∀ (S : Finset ι) (v : Cube ι), |∑ x, w x * pattern S v x| ≤ A

private def Stable (f : Func ι) (k : ℕ) : Prop :=
  ∀ (w : Func ι) (A : ℝ), 0 ≤ A → Tested w A →
    Tested (fun x => w x * f x) (2^k * A)

private theorem uniform_fair (q : ℕ) :
    UniformThrough (ι := ι) (fun _ => (1/2:ℝ)^(Fintype.card ι)) q := by
  intro S _ v
  let g (i : ι) (b : Bool) : ℝ :=
    if i ∈ S then (if b = v i then 1/2 else 0) else 1/2
  have atom (x : Cube ι) :
      (if ∀ i ∈ S, x i = v i then (1/2:ℝ)^(Fintype.card ι) else 0) =
        ∏ i, g i (x i) := by
    split
    · rename_i h
      rw [← card_univ, ← prod_const]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨hi,ne⟩ := Classical.not_imp.mp hi
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, ne] : g i (x i) = 0)).symm
  have each (i : ι) : (∑ b, g i b) = if i ∈ S then (1/2:ℝ) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hv : v i <;> norm_num [g, hi, hv]
  simp_rw [atom]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) g]
  simp_rw [each]
  rw [← prod_subset (subset_univ S) (fun i _ hi => if_neg hi)]
  simpa only [prod_const] using
    (prod_congr (s₁ := S) (s₂ := S) (f := fun i => if i ∈ S then (1/2:ℝ) else 1)
      (g := fun _ => (1/2:ℝ)) rfl (fun i hi => if_pos hi))

private theorem long_mass {q : ℕ} {P : Func ι} (hp : ∀ x, 0 ≤ P x)
    (hu : UniformThrough P q) (S : Finset ι) (hs : q ≤ S.card) (v : Cube ι) :
    0 ≤ (∑ x, if ∀ i ∈ S, x i = v i then P x else 0) ∧
    (∑ x, if ∀ i ∈ S, x i = v i then P x else 0) ≤ (1/2:ℝ)^q := by
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq hs
  constructor
  · exact sum_nonneg fun x _ => by split <;> simp [hp x]
  calc
    _ ≤ ∑ x, if ∀ i ∈ T, x i = v i then P x else 0 := by
      refine sum_le_sum ?_
      intro x _
      by_cases h : ∀ i ∈ S, x i = v i
      · rw [if_pos h, if_pos (fun i hi => h i (sub hi))]
      · rw [if_neg h]
        split <;> simp [hp x]
    _ = _ := by rw [hu T card.le v, card]

private theorem initial {q : ℕ} {P Q : Func ι} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hu : UniformThrough P q) (hv : UniformThrough Q q) :
    Tested (fun x => P x - Q x) ((1/2:ℝ)^q) := by
  intro S v
  simp only [sub_mul, sum_sub_distrib]
  simp only [pattern, mul_ite, mul_one, mul_zero]
  by_cases hs : S.card ≤ q
  · rw [hu S hs v, hv S hs v, sub_self, abs_zero]
    positivity
  obtain ⟨p0,p1⟩ := long_mass hp hu S (le_of_not_ge hs) v
  obtain ⟨q0,q1⟩ := long_mass hq hv S (le_of_not_ge hs) v
  exact abs_le.mpr ⟨by linarith only [p0,q1], by linarith only [p1,q0]⟩

private theorem stable_one : Stable (ι := ι) (fun _ => 1) 0 := by
  intro w A _ hw
  simpa using hw

private theorem stable_pattern (S : Finset ι) (v : Cube ι) : Stable (pattern S v) 0 := by
  intro w A ha hw T u
  rw [pow_zero, one_mul]
  simp only [mul_assoc]
  by_cases h : ∃ y : Cube ι, (∀ i ∈ S, y i = v i) ∧ (∀ i ∈ T, y i = u i)
  · obtain ⟨y,hy,hz⟩ := h
    have merge (x : Cube ι) :
        pattern S v x * pattern T u x = pattern (S ∪ T) y x := by
      have iff : (∀ i ∈ S ∪ T, x i = y i) ↔
          (∀ i ∈ S, x i = v i) ∧ (∀ i ∈ T, x i = u i) := by
        constructor
        · intro hx
          exact ⟨fun i hi => (hx i (mem_union_left _ hi)).trans (hy i hi),
            fun i hi => (hx i (mem_union_right _ hi)).trans (hz i hi)⟩
        · rintro ⟨hs,ht⟩ i hi
          rcases mem_union.mp hi with a|a
          · exact (hs i a).trans (hy i a).symm
          · exact (ht i a).trans (hz i a).symm
      simp only [pattern, iff]
      by_cases hs : ∀ i ∈ S, x i = v i
      · rw [if_pos hs, one_mul]
        by_cases ht : ∀ i ∈ T, x i = u i
        · rw [if_pos ht, if_pos ⟨hs,ht⟩]
        · rw [if_neg ht, if_neg (fun h => ht h.2)]
      · rw [if_neg hs, zero_mul, if_neg (fun h => hs h.1)]
    simp_rw [merge]
    exact hw _ _
  · have zero (x : Cube ι) : pattern S v x * pattern T u x = 0 := by
      by_cases hs : ∀ i ∈ S, x i = v i
      · have ht : ¬ ∀ i ∈ T, x i = u i := fun ht => h ⟨x,hs,ht⟩
        simp [pattern, ht]
      · simp [pattern, hs]
    simpa only [zero, mul_zero, sum_const_zero, abs_zero] using ha

variable {f g : Func ι} {k j : ℕ}

private theorem Stable.mono (hf : Stable f k) (h : k ≤ j) : Stable f j := by
  intro w A ha hw S v
  exact (hf w A ha hw S v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) ha)

private theorem Stable.mul (hf : Stable f k) (hg : Stable g j) :
    Stable (fun x => f x * g x) (k+j) := by
  intro w A ha hw
  have both := hg _ _ (by positivity) (hf w A ha hw)
  rw [Nat.add_comm, pow_add, mul_assoc]
  simpa only [mul_assoc] using both

private theorem Stable.edge (hf : Stable f k) (b : Bool) : Stable (polarity b f) (k+1) := by
  cases b
  · simpa [polarity] using hf.mono (Nat.le_succ k)
  intro w A ha hw S v
  have h1 : A ≤ 2^k*A := le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))
  simp only [polarity, if_true, mul_sub, mul_one, sub_mul, sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (hw S v) (hf w A ha hw S v)).trans ?_)
  rw [pow_succ]
  linarith only [h1]

private theorem stable_prod {r : ℕ} (f : Fin r → Func ι) (h : ∀ i, Stable (f i) k)
    (s : Finset (Fin r)) : Stable (fun x => ∏ i ∈ s, f i x) (s.card * k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (stable_one (ι := ι))
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, add_mul, one_mul]
    rw [Nat.add_comm]
    exact (h i).mul ih

private theorem gate_bound {M D : ℕ} (hm : 1 ≤ M) (hf : Gate M D f) :
    ∀ b, Stable (polarity b f) ((M+1)^D) := by
  induction hf with
  | one =>
    intro b
    rw [pow_zero]
    exact stable_one.edge b
  | @node d r hr S v flags children _ ih =>
    intro b
    have prod := stable_prod (fun i => polarity (flags i) (children i))
      (fun i => ih i (flags i)) univ
    rw [card_univ, Fintype.card_fin] at prod
    refine (((stable_pattern S v).mul prod).edge b).mono ?_
    rw [zero_add, pow_succ', add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hr) (one_le_pow₀ (hm.trans (Nat.le_succ M)))

end Extreme

open Extreme in
theorem extreme_independence {M D l : ℕ} (hm : 1 ≤ M) (h : (M+1)^D ≤ l)
    (P F : Func ι) (hp : ∀ x, 0 ≤ P x) (ht : (∑ x, P x) = 1)
    (hu : UniformThrough P (2*l)) (hf : Circuit M D F) :
    |(∑ x, P x * F x) - ∑ x, ((1/2:ℝ)^(Fintype.card ι)) * F x| ≤ (1/2:ℝ)^l := by
  have _total := ht -- The empty pattern in hu also enforces total mass one.
  obtain ⟨g,b,hg,rfl⟩ := hf
  have start := initial hp (fun _ => by positivity) hu (uniform_fair (2*l))
  have tested := (gate_bound hm hg b).mono h _ _ (by positivity) start
  have bound := tested ∅ (fun _ => true)
  simp only [pattern, notMem_empty, false_implies, implies_true, if_true, mul_one,
    sub_mul, sum_sub_distrib] at bound
  refine bound.trans_eq ?_
  rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

#print axioms extreme_independence

end
end AC
