import TransferExpand
import TransferReplace
import TransferScalar
import TransferCutoff
import WMain

/-! Exact finite transfer for a selected family of Boolean children.
The smooth cutoff and derivative theorem are discharged internally. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]

def cost : ℝ := 20736 / ((1/2) * (Real.exp (-11) / 2048))

theorem cost_ge : 1 ≤ cost := by
  have he : Real.exp (-11) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [cost, le_div_iff₀ (by positivity)]
  linarith

theorem derivative : Simultaneous 2048 (1/2) cost := by
  have he := Real.exp_pos (-11)
  have he1 : Real.exp (-11) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  intro ι I _ _ _ _ L W P f g
  exact simultaneous (α := 2048) (η := 1/2) (τ := Real.exp (-11) / 2048)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by linarith) (by linarith) L W P f g

private theorem geom {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/2) (n : ℕ) :
    (∑ a ∈ range n, θ^a) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ]
    rw [← sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih ht]

theorem sum_pairs {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/2) (W : ℕ) :
    (∑ a ∈ range (W+1), ∑ b ∈ range (W+1),
      if 0 < a+b then θ^(a+b) else 0) ≤ 6*θ := by
  let s := ∑ b ∈ range W, θ^b
  have h : s ≤ 2 := geom ht hu W
  have hp : 0 ≤ s := sum_nonneg fun _ _ => pow_nonneg ht _
  have g : (∑ b ∈ range (W+1), θ^b) = s*θ + 1 := by
    rw [sum_range_succ']
    simp_rw [pow_succ]
    rw [← sum_mul, pow_zero]
  have zero : (∑ b ∈ range (W+1), if 0 < 0+b then θ^(0+b) else 0) = s*θ := by
    rw [sum_range_succ']
    simp [pow_succ,s,sum_mul]
  rw [sum_range_succ', zero]
  have step (a : ℕ) :
      (∑ b ∈ range (W+1), if 0 < a+1+b then θ^(a+1+b) else 0) =
        θ^a*θ*(s*θ+1) := by
    have pos (b : ℕ) : 0 < a+1+b := by omega
    simp only [pos, if_true, pow_add]
    rw [← mul_sum, g, pow_one]
  simp_rw [step]
  rw [← sum_mul, ← sum_mul]
  change s*θ*(s*θ+1)+s*θ ≤ _
  have hb : s*θ ≤ 2*θ := mul_le_mul_of_nonneg_right h ht
  linarith [mul_le_mul_of_nonneg_left (show s*θ+1 ≤ 2 by linarith) (mul_nonneg hp ht)]


structure Ready (L W : ℕ) (R : Fn ι) (f p : I → Fn ι) : Prop where
  approx : ∀ i, Approx R (f i) (p i) L
  joint : ∀ i, Joint R (f i) L

structure Family (L W : ℕ) (F : Fn ι) (a f p : I → Fn ι) : Prop where
  card : (Fintype.card I : ℝ) ≤ Real.exp (2*L)
  boolean : ∀ x, F x = 0 ∨ F x = 1
  child : ∀ i x, f i x = 0 ∨ f i x = 1
  bit : ∀ i x, a i x = 0 ∨ a i x = 1
  unique : ∀ x i j, a i x = 1 → a j x = 1 → i = j
  partition : ∀ x, ∑ i, a i x = F x
  hit : ∀ i x, a i x * f i x = a i x
  miss : ∀ i x, f i x * (1-F x) = 0
  low : ∀ i, Witness.low (p i) W
  restricted : ∀ i, Restricted (f i) L W 2048 (1/2)

structure Sample (J : ℕ) (R : Fn ι) : Prop where
  nn : ∀ x, 0 ≤ R x
  total : ∑ x, R x = 1
  moments : Match R (2*J)

theorem fair_sample (ι : Type) [Fintype ι] [DecidableEq ι] (J : ℕ) :
    Sample J (Q ι) :=
  ⟨fun _ => fair_nn ι, fair_total ι, match_Q ι _⟩


variable {L W k : ℕ} {R T F : Fn ι} {a f p : I → Fn ι} {θ : ℝ} {φ : ℤ → ℝ}

theorem gap_bound (hl : 1 ≤ L) (hw : L ≤ W) (hk : W ≤ k)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/2) (htk : (64*cost*harm (2*W))^2 * W ≤ θ^2 * k)
    (hs : Smooth W k φ) (hr : Sample (2*k+W) R) (hT : Sample (2*k+W) T)
    (fam : Family L W F a f p) (dr : Ready L W R f p) (dt : Ready L W T f p) :
    |gap φ R T F (fun x => 1-F x)| ≤ 6*θ + 2 * Real.exp (-198*(L:ℝ)) := by
  let g : Fn ι := fun x => 1-F x
  have gb (x) : g x = 0 ∨ g x = 1 := by
    rcases fam.boolean x with h|h <;> simp [g,h]
  have ng := bit_norm hT.nn hT.total gb
  have hc : |comm φ R T g a p| ≤ 6*θ := by
    rw [expand_comm hs R T g a p fam.low]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (sum_pairs ht hu W)
    apply sum_le_sum
    intro i hi
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    by_cases h : 0 < i+j
    · simp only [if_pos h]
      have hij : i+j ≤ 2*W := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        omega
      apply le_of_sq_le_sq _ (pow_nonneg ht _)
      rw [sq_abs]
      apply (Review.selected_simultaneous derivative L W R f p hl hw fam.card hr.nn
        hr.total (match_down hr.moments (by omega)) fam.child fam.low dr.approx dr.joint
        fam.restricted a fam.bit fam.unique _ i j h).trans
      refine le_trans ?_ (pair_scalar (hl.trans hw) hk cost_ge ht htk h)
      have hd : 0 ≤ cost := le_trans zero_le_one cost_ge
      exact mul_le_mul_of_nonneg_left (y_bound hs hr.moments hT.nn hT.moments g ng hij)
        (by positivity)
    · simp [h]

  have e := gap_comm hs hr.nn hr.total hT.nn hT.total hr.moments hT.moments
    fam.bit gb fam.partition fam.hit fam.miss dr.approx dt.approx
  have b : (Fintype.card I : ℝ) * (2 * Real.exp (-200*(L:ℝ))) ≤
      2 * Real.exp (-198*(L:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right fam.card (by positivity : 0 ≤ 2 *
      Real.exp (-200*(L:ℝ)))).trans
    rw [mul_left_comm, ← Real.exp_add, show 2*(L:ℝ) + -200*L = -198*L by ring]
  change |gap φ R T F g| ≤ _
  rw [← add_sub_cancel_right (gap φ R T F g) (comm φ R T g a p)]
  exact (abs_sub _ _).trans ((add_le_add (e.trans b) hc).trans_eq (add_comm _ _))

theorem finite_transfer (hl : 1 ≤ L) (hw : L ≤ W) (hk : W ≤ k)
    (ht : 0 ≤ θ) (hu : θ ≤ 1/2) (htk : (64*cost*harm (2*W))^2 * W ≤ θ^2 * k)
    (hr : Sample (2*k+W) R) (hT : Sample (2*k+W) T)
    (fam : Family L W F a f p) (dr : Ready L W R f p) (dt : Ready L W T f p) :
    |(∑ x, R x * F x) - ∑ x, T x * F x| ≤ 12*θ + 4 * Real.exp (-198*(L:ℝ)) := by
  obtain ⟨φ, hs⟩ := smooth_exists W k (hl.trans hw) hk
  rw [← gap_diff hs hr.moments hT.moments]
  apply (abs_sub _ _).trans
  exact (add_le_add (gap_bound hl hw hk ht hu htk hs hr hT fam dr dt)
    (gap_bound hl hw hk ht hu htk hs hT hr fam dt dr)).trans_eq (by ring)

#print axioms finite_transfer
end
end CircuitTransfer
