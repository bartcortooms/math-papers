import ExpectedCircuit
import TransferForm
import TransferLaw

/-!
Count the short literal blocks when unrolling a circuit. A gate with a
long literal block may be discarded, since satisfying even a chosen
t-subset of its tests costs 2^(-t) under every matching law.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [DecidableEq ι] {M d t : ℕ}

omit [DecidableEq ι] in
private theorem gate_bit {f : Fn ι} (hf : AC.Gate M d f) (x : Bits ι) :
    f x = 0 ∨ f x = 1 := by
  induction hf with
  | one => exact Or.inr rfl
  | @node d r _ S v b f _ ih =>
    dsimp only
    have bit (i : Fin r) : AC.polarity (b i) (f i) x = 0 ∨
        AC.polarity (b i) (f i) x = 1 := by
      cases hb : b i <;> rcases ih i with h|h <;> simp [AC.polarity,h]
    by_cases hz : ∃ i, AC.polarity (b i) (f i) x = 0
    · obtain ⟨i,hi⟩ := hz
      exact Or.inl (by rw [prod_eq_zero (mem_univ i) hi, mul_zero])
    have hprod : (∏ i, AC.polarity (b i) (f i) x) = 1 :=
      prod_eq_one fun i _ => (bit i).resolve_left (fun h => hz ⟨i,h⟩)
    rw [hprod, mul_one]
    unfold AC.pattern
    split <;> simp

private theorem form_zero (ι : Type) (d : ℕ) : Form (ι := ι) (d+1) 0 (fun _ => 0) := by
  simpa [dual] using Form.cons true (Form.one (ι := ι) d) (Form.one (d+1))

private theorem form_pattern (S : Finset ι) (v : Bits ι) (d : ℕ) :
    Form (d+1) S.card (AC.pattern S v) := by
  induction S using Finset.induction_on with
  | empty => simpa [AC.pattern] using Form.one (ι := ι) (d+1)
  | @insert i S hi ih =>
    have eq : AC.pattern (insert i S) v =
        fun x => literal i (v i) x * AC.pattern S v x := by
      funext x
      by_cases h : x i = v i <;> simp [AC.pattern,literal,h]
    rw [eq,card_insert_of_notMem hi,Nat.add_comm S.card 1]
    exact Form.cons false (Form.lit d i (v i)) ih

omit [DecidableEq ι] in
private theorem form_children {r : ℕ} (b : Fin r → Bool) (n : Fin r → ℕ)
    (g : Fin r → Fn ι) (hg : ∀ i, Form d (n i) (g i)) (T : Finset (Fin r)) :
    Form (d+1) (∑ i ∈ T, n i) (fun x => ∏ i ∈ T, AC.polarity (b i) (g i) x) := by
  induction T using Finset.induction_on with
  | empty => simpa using Form.one (ι := ι) (d+1)
  | @insert i T hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    exact Form.cons (b i) (hg i) ih

private theorem size_node {r : ℕ} (hr : r ≤ M) {s : ℕ} (hs : s ≤ t)
    (n : Fin r → ℕ) (hn : ∀ i, n i ≤ t*(M+1)^d) :
    s + ∑ i, n i ≤ t*(M+1)^(d+1) := by
  have hbase : s ≤ t*(M+1)^d :=
    hs.trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ ≤ t*(M+1)^d + ∑ _i : Fin r, t*(M+1)^d :=
      Nat.add_le_add hbase (sum_le_sum fun i _ => hn i)
    _ = t*(M+1)^d + r*(t*(M+1)^d) := by simp
    _ ≤ t*(M+1)^d + M*(t*(M+1)^d) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
    _ = _ := by rw [pow_succ]; ring

/- For a short block, a disagreement must originate at a child. -/
omit [DecidableEq ι] in
private theorem disagree {r : ℕ} (f g : Fin r → Fn ι) (F G : Fn ι) (x : Bits ι)
    (hf : ∀ i, f i x = 0 ∨ f i x = 1) (hg : ∀ i, g i x = 0 ∨ g i x = 1)
    (hF : F x = 0 ∨ F x = 1) (hG : G x = 0 ∨ G x = 1)
    (agree : (∀ i, f i x = g i x) → F x = G x) :
    |F x - G x| ≤ ∑ i, |f i x - g i x| := by
  by_cases same : ∀ i, f i x = g i x
  · rw [agree same, sub_self, abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨i,hi⟩ := not_forall.mp same
  have one : |f i x - g i x| = 1 := by
    rcases hf i with a|a <;> rcases hg i with b|b <;> simp [a,b] at hi ⊢
  have small : |F x - G x| ≤ 1 := by
    rcases hF with a|a <;> rcases hG with b|b <;> simp [a,b]
  refine small.trans ?_
  rw [← one]
  exact single_le_sum (f := fun j => |f j x - g j x|) (fun _ _ => abs_nonneg _) (mem_univ i)

variable [Fintype ι]

private theorem unroll_l1 {f : Fn ι} (hf : AC.Gate M d f) (ht : 1 ≤ t) (hM : 1 ≤ M) :
    ∃ (n : ℕ) (g : Fn ι), n ≤ t * (M+1)^d ∧ Form d n g ∧
      ∀ P : Fn ι, (∀ x, 0 ≤ P x) → Match P t →
        (∑ x, P x * |f x - g x|) ≤ ((M:ℝ)+1)^d * (1/2:ℝ)^t := by
  have capacity (j : ℕ) : 1 ≤ t * (M+1)^j :=
    one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (hM.trans (Nat.le_succ M)))
  induction hf with
  | one =>
    refine ⟨0,fun _ => 1,zero_le_one.trans (capacity _),Form.one _,?_⟩
    intro P _ _
    simp only [sub_self, abs_zero, mul_zero, sum_const_zero]
    positivity
  | @node d r hr S v b f child ih =>
    let F : Fn ι := fun x => AC.pattern S v x * ∏ i, AC.polarity (b i) (f i) x
    have hF : AC.Gate M (d+1) F := AC.Gate.node hr S v b f child
    by_cases large : t ≤ S.card
    · obtain ⟨T,sub,card⟩ := exists_subset_card_eq large
      refine ⟨0,fun _ => 0,zero_le_one.trans (capacity _),form_zero ι d,?_⟩
      intro P hn hm
      calc
        _ ≤ ∑ x, if ∀ i ∈ T, x i = v i then P x else 0 := by
          apply sum_le_sum
          intro x _
          change P x * |F x - 0| ≤ _
          by_cases h : ∀ i ∈ T, x i = v i
          · rw [if_pos h]
            rcases gate_bit hF x with z|z <;> simp [z,hn x]
          · have fail : ¬ ∀ i ∈ S, x i = v i :=
              fun a => h (fun i hi => a i (sub hi))
            simp [F, AC.pattern, h, fail]
        _ = (1/2:ℝ)^t := by rw [hm T card.le v, card]
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
    let n (i : Fin r) := (ih i).choose
    let g (i : Fin r) := (ih i).choose_spec.choose
    have spec (i : Fin r) := (ih i).choose_spec.choose_spec
    have hform (i : Fin r) : Form d (n i) (g i) := (spec i).2.1
    let G : Fn ι := fun x => AC.pattern S v x * ∏ i, AC.polarity (b i) (g i) x
    have hG : Form (d+1) (S.card + ∑ i, n i) G :=
      (form_pattern S v d).append (form_children b n g hform univ) (by omega)
    refine ⟨_,G,size_node hr (le_of_not_ge large) n (fun i => (spec i).1),hG,?_⟩
    intro P hn hm
    calc
      _ ≤ ∑ x, P x * ∑ i, |f i x - g i x| := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hn x)
        refine disagree f g F G x (fun i => gate_bit (child i) x)
          (fun i => (hform i).bit x) (gate_bit hF x) (hG.bit x) ?_
        intro same
        simp only [F,G,AC.polarity,same]
      _ = ∑ i, ∑ x, P x * |f i x - g i x| := by
        simp only [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _i : Fin r, ((M:ℝ)+1)^d * (1/2:ℝ)^t :=
        sum_le_sum fun i _ => (spec i).2.2 P hn hm
      _ = (r:ℝ) * (((M:ℝ)+1)^d * (1/2:ℝ)^t) := by simp
      _ ≤ ((M:ℝ)+1) * (((M:ℝ)+1)^d * (1/2:ℝ)^t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr.trans (Nat.le_succ M)) (by positivity)
      _ = _ := by rw [pow_succ', mul_assoc]

/-- The approximating formula is chosen before the matching law. -/
theorem unroll {f : Fn ι} (hf : AC.Gate M d f) (ht : 1 ≤ t) (hM : 1 ≤ M) :
    ∃ (n : ℕ) (g : Fn ι), n ≤ t * (M+1)^d ∧ Form d n g ∧
      ∀ P : Fn ι, (∀ x, 0 ≤ P x) → Match P t →
        |(∑ x, P x * f x) - ∑ x, P x * g x| ≤ ((M:ℝ)+1)^d * (1/2:ℝ)^t := by
  obtain ⟨n,g,hn,hg,h⟩ := unroll_l1 hf ht hM
  refine ⟨n,g,hn,hg,?_⟩
  intro P hp hm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h P hp hm))
  apply sum_le_sum
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hp x)]

#print axioms unroll

end
end CircuitTransfer
