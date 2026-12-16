import ExpectedDL
import DLMain
import DLSize

/-! No theorem of the paper is a hypothesis of these public statements. -/
namespace DLCheck
open Finset
open scoped Classical
noncomputable section

theorem listResult : ListEstimate := by
  intro n m w d vars val P p A hw hd width cover hp hn hP
  let choices (x : Fin n → Bool) := univ.filter (fun j => ∀ i ∈ vars j, x i = val j i)
  have ex (x : Fin n → Bool) : (choices x).Nonempty := by
    obtain ⟨j,hj⟩ := cover x
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let R : DL.Rules (Fin n) m w :=
    { vars := vars, val := val, width := width
      win := fun x => (choices x).min' (ex x)
      hit := fun x => (mem_filter.mp (min'_mem (choices x) (ex x))).2
      first := fun x j hj => min'_le (choices x) j (mem_filter.mpr ⟨mem_univ _,hj⟩) }
  let b := fun j : Fin m => if j ∈ A then (1:ℝ) else 0
  have hb (j : Fin m) : |b j| ≤ 1 := by by_cases hj : j ∈ A <;> simp [b, hj]
  have winner (x : Fin n → Bool) : (∃ j ∈ A, (∀ i ∈ vars j, x i = val j i) ∧
        ∀ l < j, ¬ (∀ i ∈ vars l, x i = val l i)) ↔ R.win x ∈ A := by
    constructor
    · rintro ⟨j,hj,hit,first⟩
      have h := le_antisymm (R.first x j hit) (le_of_not_gt fun h => first _ h (R.hit x))
      exact h.symm ▸ hj
    · intro hx
      exact ⟨_,hx,R.hit x,fun l hl hh => (not_le_of_gt hl) (R.first x l hh)⟩
  have h := DL.first_rule_all R hw d hd P p hp hn (by
    intro t ht v
    refine Eq.trans ?_ (hP t ht v)
    apply sum_congr rfl
    intro x _
    split <;> rfl) b hb
  simpa only [b, DL.law, DL.bm, mul_ite, mul_one, mul_zero, winner] using h

theorem directDNF {α : Type} [Fintype α] [DecidableEq α] {s w d : ℕ}
    (vars : Fin s → Finset α) (val : Fin s → DL.Bits α)
    (hw : 1 ≤ w) (hd : (400:ℝ)*w*(DL.harm (2*w))^2 ≤ d)
    (P : DL.Bits α → ℝ) (hn : ∀ x, 0 ≤ P x)
    (hP : DL.Local P (fun _ => 1/2) (4*d+4*w)) :
    |(∑ x, P x * DL.dnf vars val x) -
      ∑ x, DL.law (fun _ => 1/2) x * DL.dnf vars val x| ≤
      2 * (Real.sqrt 2 * Real.exp (-(d:ℝ)/(1024*w))) + s * (1/2:ℝ)^w :=
  DL.dnf_size_bound (fun {_ _} => DL.first_rule) vars val hw hd P hn hP

theorem dnfResult : DNFEighth := by
  intro n s vars val P hn hP
  have hl : DL.Local P (fun _ => 1/2) (DL.sizeOrder s) := by
    apply DL.local_of_patterns
    intro t ht v
    refine Eq.trans ?_ ((hP t ht v).trans ?_)
    · apply sum_congr rfl
      intro x _
      split <;> rfl
    · simp only [show (1:ℝ)-1/2 = 1/2 by norm_num, ite_self, prod_const]
  have h := DL.dnf_constant_error (fun {_ _} => DL.first_rule) vars val P hn hl
  have uniform (x : Fin n → Bool) :
      DL.law (fun _ => 1/2) x = (1/2:ℝ)^n := by
    simp only [DL.law, DL.bm, show (1:ℝ)-1/2 = 1/2 by norm_num, ite_self, prod_const, card_univ, Fintype.card_fin]
  simpa only [uniform, DL.dnf, mul_ite, mul_one, mul_zero] using h

#print axioms listResult
#print axioms directDNF
#print axioms dnfResult
end
end DLCheck
