import MultiLeaves
import MultiLayer

/-!
Use a common tree at each layer. Doubling the precision at the next
layer pays for every leaf of the current tree. The number of terminals
controls the residual certificate width, independently of the precision.
-/
namespace CircuitTransfer
open Finset Witness

private theorem compare_prob {w : ℕ} (hw : 1 ≤ w) :
    multiP w ≤ 1/(128*(w:ℝ)) ∧ 1/(128*(w:ℝ)) ≤ 1 := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (by linarith only [hw'])
  · exact (div_le_one (by positivity)).mpr (by linarith only [hw'])

private theorem prob_cap {w : ℕ} (hw : 1 ≤ w) : multiP w ≤ 1 :=
  (compare_prob hw).1.trans (compare_prob hw).2

private theorem depth_budget (d u : ℕ) : u + 4^d * (2*u) ≤ 4^(d+1)*u := by
  rw [pow_succ]
  have hu := Nat.le_mul_of_pos_left u (by positivity : 0 < (4:ℕ)^d)
  linarith only [hu, Nat.zero_le u]

private theorem leaf_budget (d u : ℕ) :
    2*(1/2:ℝ)^u + 2^u*((d:ℝ)*(2*(1/2:ℝ)^(2*u))) =
      ((d+1:ℕ):ℝ)*(2*(1/2:ℝ)^u) := by
  have cancel : (2:ℝ)^u * (1/2)^u = 1 := by rw [← mul_pow]; norm_num
  rw [two_mul u, pow_add]
  calc
    _ = 2*(1/2:ℝ)^u + (2^u * (1/2)^u) * ((d:ℝ)*(2*(1/2:ℝ)^u)) := by ring
    _ = _ := by rw [cancel]; push_cast; ring

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private theorem risk_cap (f : Fn ι) (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    risk f D p ≤ 1 := by
  calc
    _ ≤ ∑ _x : Bits ι, fair ι * ∑ S : Finset ι, mask p S * 1 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (mask_nn hp hu S)
      unfold bad
      split <;> norm_num
    _ = _ := by simp only [mul_one, mask_total, fair_total]

private theorem common_stage (sw : MultiSwitch) {w r t D : ℕ}
    (hw : 1 ≤ w) (hr : 1 ≤ r) (l : List (Fn ι)) (hl : l.length ≤ 2^r)
    (hz : ∀ g ∈ l, HasZero g w) (f : Fn ι) {q B : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hb : 0 ≤ B)
    (leaf : ∀ (x : Bits ι) (S : Finset ι), (∀ g ∈ l, Easy g x S r) →
      risk (specialize f x S) D q ≤ B) :
    risk f (t+D) (multiP w * q) ≤ 2*(1/2:ℝ)^t + 2^t*B := by
  have hp : 0 ≤ multiP w := by unfold multiP; positivity
  have point (x : Bits ι) (S : Finset ι) :
      risk (specialize f x S) (t+D) q ≤ manyBad l r t x S + 2^t*B := by
    unfold manyBad
    split
    · rename_i h
      rw [zero_add]
      exact common_leaves hq hq' hb leaf x S h
    · exact (risk_cap _ _ hq hq').trans (le_add_of_nonneg_right (by positivity))
  rw [risk_comp]
  calc
    _ ≤ ∑ x, fair ι * ∑ S, mask (multiP w) S * (manyBad l r t x S + 2^t*B) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point x S)
          (mask_nn hp (prob_cap hw) S)) (fair_nn ι)
    _ = (∑ x, fair ι * ∑ S, mask (multiP w) S * manyBad l r t x S) + 2^t*B := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, mask_total, fair_total, one_mul]
    _ ≤ _ := add_le_add (sw l hw hr hl hz t) le_rfl

private theorem layer_risk (sw : MultiSwitch) {w d n r u : ℕ} {f : Fn ι}
    (hr : 1 ≤ r) (hn : n ≤ 2^r) (hd : 1 ≤ d) (hw : 1 ≤ w) (hu : 1 ≤ u)
    (hf : Layer w d n f) :
    risk f (4^d*u) (multiSurvival d w r) ≤ (d:ℝ)*(2*(1/2:ℝ)^u) := by
  induction d, hd using Nat.le_induction generalizing w u f with
  | base =>
    obtain ⟨bit, cert⟩ := layer_zero hf
    have hp : 0 ≤ multiP w := by unfold multiP; positivity
    rw [multiSurvival, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul, pow_one]
    apply (risk_mono f _ hp (compare_prob hw).1 (compare_prob hw).2).trans
    apply (cert_switch bit hw cert (Or.inl rfl) (4*u)).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
  | succ d hd ih =>
    obtain ⟨l, hl, hz, cut⟩ := layer_cut hr hd hf
    let q := multiSurvival d r r
    let B := (d:ℝ)*(2*(1/2:ℝ)^(2*u))
    have hp : 0 ≤ multiP w := by unfold multiP; positivity
    have hq : 0 ≤ q := by unfold q multiSurvival multiP; positivity
    have cap : q ≤ 1 :=
      mul_le_one₀ (prob_cap hr) (by unfold multiP; positivity)
        (pow_le_one₀ (by unfold multiP; positivity) (prob_cap hr))
    have split : multiSurvival (d+1) w r = multiP w * q := by
      unfold q multiSurvival
      rw [Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel hd]
    have leaf (x : Bits ι) (S : Finset ι) (ok : ∀ g ∈ l, Easy g x S r) :
        risk (specialize f x S) (4^d*(2*u)) q ≤ B :=
      ih hr (by omega : 1 ≤ 2*u) (cut x S ok)
    rw [split]
    apply (risk_deeper f (mul_nonneg hp hq) (mul_le_one₀ (prob_cap hw) hq cap)
      (depth_budget d u)).trans
    exact (common_stage sw hw hr l (hl.trans hn) hz f hq cap
      (by unfold B; positivity : 0 ≤ B) leaf).trans_eq (leaf_budget d u)

/-- Common switching with residual width r gives the requested depth
and failure probability uniformly for all formulas of size at most 2^r. -/
theorem multi_risk (sw : MultiSwitch) : MultiRisk := by
  intro ι _ _ d n r u f hd hr hu hn hf
  exact layer_risk sw hr hn hd le_rfl hu (layer_form hf)

#print axioms multi_risk

end CircuitTransfer
