import TransferDefs
import WMask
import WFourier

/-! Composition and monotonicity of the probability of exceeding a fixed
decision tree depth under a fair random restriction. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [DecidableEq ι]

/-- Retain the bits of y on S, fixing every other coordinate to x. -/
def splice (x : Bits ι) (S : Finset ι) (y : Bits ι) : Bits ι :=
  fun i => if i ∈ S then y i else x i

def specialize (f : Fn ι) (x : Bits ι) (S : Finset ι) : Fn ι :=
  fun y => f (splice x S y)

private theorem depth_succ {f : Fn ι} {x : Bits ι} {S : Finset ι} {D : ℕ}
    (h : Easy f x S D) : Easy f x S (D+1) := by
  induction h with
  | leaf h => exact Easy.leaf h
  | query i hi _ ih => exact Easy.query i hi ih

private theorem easy_shrink {f : Fn ι} {x : Bits ι} {S T : Finset ι} {D : ℕ}
    (h : Easy f x S D) (sub : T ⊆ S) : Easy f x T D := by
  induction h generalizing T with
  | leaf h =>
    exact Easy.leaf fun y hy => h y fun j hj => hy j (fun hj' => hj (sub hj'))
  | @query x S D i hi _ ih =>
    by_cases hit : i ∈ T
    · apply Easy.query i hit
      intro b
      exact ih b (erase_subset_erase i sub)
    · have hsub : T ⊆ S.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨fun e => hit (e ▸ hj), sub hj⟩
      simpa [setBit] using depth_succ (ih (x i) hsub)

private theorem splice_set {S : Finset ι} {i : ι} (hi : i ∈ S) (x y : Bits ι) (b : Bool) :
    splice x S (setBit y i b) = setBit (splice x S y) i b := by
  funext j
  by_cases e : j = i
  · subst j
    simp [splice, setBit, hi]
  · simp [splice, setBit, e]

private theorem inter_drop (S T : Finset ι) (i : ι) :
    S ∩ T.erase i = (S ∩ T).erase i := by
  ext j
  by_cases e : j = i <;> simp [e]

/-- Queries outside the first mask are redundant. Conversely a tree on
the intersection can use the same queries on the specialized function. -/
theorem easy_specialize (f : Fn ι) (x : Bits ι) (S : Finset ι)
    (y : Bits ι) (T : Finset ι) (D : ℕ) :
    Easy (specialize f x S) y T D ↔ Easy f (splice x S y) (S ∩ T) D := by
  constructor
  · intro h
    induction h with
    | @leaf y T D h =>
      apply Easy.leaf
      intro z hz
      have agree : ∀ j, j ∉ T → splice y S z j = y j := by
        intro j hj
        by_cases hit : j ∈ S
        · have e := hz j (by simp [hj])
          simpa [splice, hit] using e
        · simp [splice, hit]
      have eq : splice x S (splice y S z) = z := by
        funext j
        by_cases hit : j ∈ S
        · simp [splice, hit]
        · simpa [splice, hit] using (hz j (by simp [hit])).symm
      simpa only [specialize, eq] using h _ agree
    | @query y T D i hi _ ih =>
      by_cases hit : i ∈ S
      · apply Easy.query i (mem_inter.mpr ⟨hit, hi⟩)
        intro b
        simpa only [splice_set hit, inter_drop] using ih b
      · have eq : S ∩ T.erase i = S ∩ T := by
          ext j
          by_cases e : j = i <;> simp [e, hit]
        simpa [eq, setBit] using depth_succ (ih (y i))
  · intro h
    generalize hy : splice x S y = z at h
    generalize hT : S ∩ T = U at h
    induction h generalizing y T with
    | @leaf z U D h =>
      subst z U
      apply Easy.leaf
      intro v hv
      apply h (splice x S v)
      intro j hj
      by_cases hit : j ∈ S
      · have out : j ∉ T := fun ht => hj (mem_inter.mpr ⟨hit, ht⟩)
        simp [splice, hit, hv j out]
      · simp [splice, hit]
    | @query z U D i hi _ ih =>
      subst z U
      obtain ⟨hit, live⟩ := mem_inter.mp hi
      apply Easy.query i live
      intro b
      exact ih b _ _ (splice_set hit x y b) (inter_drop S T i)

theorem bad_specialize (f : Fn ι) (D : ℕ) (x : Bits ι) (S : Finset ι)
    (y : Bits ι) (T : Finset ι) :
    bad (specialize f x S) D y T = bad f D (splice x S y) (S ∩ T) := by
  classical
  unfold bad
  exact if_congr (easy_specialize f x S y T D) rfl rfl

variable [Fintype ι]

def risk (f : Fn ι) (D : ℕ) (p : ℝ) : ℝ :=
  ∑ x, fair ι * ∑ S, mask p S * bad f D x S

/-- Swap the S-coordinates of two independent fair inputs. The first
component after this permutation is again fair. -/
private theorem splice_fair (S : Finset ι) (g : Fn ι) :
    (∑ x, fair ι * ∑ y, fair ι * g (splice x S y)) = ∑ x, fair ι * g x := by
  let swap : Bits ι × Bits ι → Bits ι × Bits ι := fun v =>
    (splice v.1 S v.2, splice v.2 S v.1)
  have inv : Function.Involutive swap := by
    intro v
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [swap, splice, hi]
  calc
    _ = ∑ x : Bits ι, ∑ _y : Bits ι, fair ι * (fair ι * g x) := by
      simp only [mul_sum]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨swap, swap, inv, inv⟩ _ _ (fun _ => rfl)
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, fair_total, one_mul]

private theorem swap_avg {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (g : A → B → ℝ) :
    (∑ a, p a * ∑ b, q b * g a b) = ∑ b, q b * ∑ a, p a * g a b := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem risk_thin (f : Fn ι) (D : ℕ) (p q : ℝ) :
    risk f D (p*q) =
      ∑ x, fair ι * ∑ S, mask p S * ∑ T, mask q T * bad f D x (S ∩ T) := by
  unfold risk
  apply sum_congr rfl
  intro x _
  rw [mask_thin p q (bad f D x)]

/-- A fresh uniform completion after the first restriction gives exactly
the risk under one restriction of survival probability p times q. -/
theorem risk_comp (f : Fn ι) (D : ℕ) (p q : ℝ) :
    risk f D (p*q) = ∑ x, fair ι * ∑ S, mask p S * risk (specialize f x S) D q := by
  have fresh (S : Finset ι) :
      (∑ x, fair ι * risk (specialize f x S) D q) =
      ∑ x, fair ι * ∑ T, mask q T * bad f D x (S ∩ T) := by
    simp_rw [risk, bad_specialize]
    exact splice_fair S (fun z => ∑ T, mask q T * bad f D z (S ∩ T))
  rw [risk_thin, swap_avg (fun _ => fair ι) (mask p)
    (fun x S => ∑ T, mask q T * bad f D x (S ∩ T)),
    swap_avg (fun _ => fair ι) (mask p) (fun x S => risk (specialize f x S) D q)]
  simp_rw [fresh]

theorem risk_mono (f : Fn ι) (D : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) : risk f D p ≤ risk f D q := by
  rcases (hp.trans hpq).eq_or_lt with z | pos
  · rw [show p = q from hpq.antisymm (z.symm.le.trans hp)]
  have lo : 0 ≤ p/q := div_nonneg hp pos.le
  have hi : p/q ≤ 1 := (div_le_one pos).mpr hpq
  have eq := risk_thin f D q (p/q)
  rw [mul_div_cancel₀ _ pos.ne'] at eq
  rw [eq, risk]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
  apply sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (mask_nn pos.le hq S)
  calc
    _ ≤ ∑ T : Finset ι, mask (p/q) T * bad f D x S := by
      apply sum_le_sum
      intro T _
      apply mul_le_mul_of_nonneg_left _ (mask_nn lo hi T)
      by_cases h : Easy f x S D
      · simp [bad, h, easy_shrink h (inter_subset_left (s₂ := T))]
      · simp only [bad, if_neg h]
        split <;> norm_num
    _ = _ := by rw [← sum_mul, mask_total, one_mul]

#print axioms easy_specialize
#print axioms risk_comp
#print axioms risk_mono

end
end CircuitTransfer
