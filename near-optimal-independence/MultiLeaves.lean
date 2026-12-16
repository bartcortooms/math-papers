import MultiDefs

/-!
Use the same fresh restriction at every leaf of a common tree. At a
query, failure at the parent implies failure on at least one branch.
This only uses a union bound, so the leaf failures can be dependent.
-/
namespace CircuitTransfer
open Finset Witness
variable {ι : Type} [DecidableEq ι]

private theorem deepen {D E : ℕ} {f : Fn ι} {x : Bits ι} {S : Finset ι}
    (h : Easy f x S D) (le : D ≤ E) : Easy f x S E := by
  induction h generalizing E with
  | leaf h => exact Easy.leaf h
  | query i hi _ ih =>
    cases E with
    | zero => omega
    | succ e => exact Easy.query i hi fun b => ih b (by omega)

private theorem splice_branch (x y : Bits ι) (S : Finset ι) (i : ι) (b : Bool) :
    splice (setBit x i b) (S.erase i) y = setBit (splice x S y) i b := by
  funext j
  by_cases e : j = i
  · subst j
    simp [splice,setBit]
  · simp [splice,setBit,e]

private theorem inter_branch (S T : Finset ι) (i : ι) :
    S.erase i ∩ T = (S ∩ T).erase i := by
  ext j
  by_cases e : j = i <;> simp [e]

/-- If the fresh restriction fixes the query bit, follow just the
corresponding branch. Otherwise query it once. -/
private theorem assemble {D : ℕ} {f : Fn ι} {x : Bits ι} {S : Finset ι} (i : ι)
    (child : ∀ b, Easy f (setBit x i b) (S.erase i) D) : Easy f x S (D+1) := by
  by_cases hi : i ∈ S
  · exact Easy.query i hi child
  · have h := child (x i)
    simp only [setBit,Function.update_eq_self,erase_eq_of_notMem hi] at h
    exact deepen h (Nat.le_succ _)

private theorem bad_union (f : Fn ι) (D : ℕ) (x : Bits ι) (S : Finset ι) (i : ι) :
    bad f (D+1) x S ≤
      bad f D (setBit x i true) (S.erase i) + bad f D (setBit x i false) (S.erase i) := by
  by_cases a : Easy f (setBit x i true) (S.erase i) D
  · by_cases b : Easy f (setBit x i false) (S.erase i) D
    · have h : Easy f x S (D+1) := assemble i (fun v => by cases v; exact b; exact a)
      simp [bad,h,a,b]
    · simp only [bad,if_pos a,if_neg b]
      split <;> norm_num
  · simp only [bad,if_neg a]
    split <;> split <;> norm_num

variable [Fintype ι]

theorem risk_deeper {D E : ℕ} (f : Fn ι) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (h : D ≤ E) :
    risk f E p ≤ risk f D p := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
  apply sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (mask_nn hp hu S)
  by_cases he : Easy f x S D
  · simp [bad,he,deepen he h]
  · simp only [bad,if_neg he]
    split <;> norm_num

private theorem risk_branch (f : Fn ι) (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (x : Bits ι) (S : Finset ι) (i : ι) :
    risk (specialize f x S) (D+1) p ≤
      risk (specialize f (setBit x i true) (S.erase i)) D p +
      risk (specialize f (setBit x i false) (S.erase i)) D p := by
  simp only [risk, ← sum_add_distrib, ← mul_add]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
  apply sum_le_sum
  intro T _
  apply mul_le_mul_of_nonneg_left _ (mask_nn hp hu T)
  simp only [bad_specialize,splice_branch,inter_branch]
  exact bad_union f D (splice x S y) (S ∩ T) i

/-- Charge the remaining failure probability to at most 2^t leaves. -/
theorem common_leaves {l : List (Fn ι)} {r t D : ℕ} {f : Fn ι} {p B : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ B)
    (leaf : ∀ (x : Bits ι) (S : Finset ι), (∀ g ∈ l, Easy g x S r) →
      risk (specialize f x S) D p ≤ B)
    (x : Bits ι) (S : Finset ι) (hc : Common l r x S t) :
    risk (specialize f x S) (t+D) p ≤ 2^t * B := by
  induction hc with
  | @leaf x S t ok =>
    refine (risk_deeper _ hp hu (Nat.le_add_left D t)).trans ((leaf x S ok).trans ?_)
    exact le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num))
  | @query x S t i _ _ ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, two_mul]
    exact (risk_branch f (t+D) hp hu x S i).trans (add_le_add (ih true) (ih false))

#print axioms risk_deeper
#print axioms common_leaves

end CircuitTransfer
