import WFourier
import WMask
import DLSwitchCore
import DLProb

/-!
Switching for real labels of the first matching rule. The canonical
batch depth controls an actual Witness.Easy tree, before assigning labels.
The switching code from the decision-list proof bounds its moment.
-/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m w : ℕ}

namespace Scan
open DL (Res Rules batch batch_none override)

def restriction (x : Bits ι) (S : Finset ι) : Res ι :=
  fun i => if i ∈ S then none else some (x i)

private theorem delta (x : Bits ι) (S : Finset ι) (r : Res ι) :
    (if restriction x S = r then (1:ℝ) else 0) =
      ∏ i, if restriction x S i = r i then (1:ℝ) else 0 := by
  by_cases h : restriction x S = r
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [if_neg h]
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

private theorem atom (q : ℝ) (r : Res ι) :
    (∑ x, fair ι * ∑ S, mask q S * (if restriction x S = r then (1:ℝ) else 0)) =
      DL.rlaw q (fun _ => 1/2) r := by
  let g (i : ι) (b : Bool) : ℝ := q * (if none = r i then 1 else 0) +
    (1-q) * (if some b = r i then 1 else 0)
  have inner (x : Bits ι) :
      (∑ S, mask q S * (if restriction x S = r then (1:ℝ) else 0)) =
        ∏ i, g i (x i) := by
    simp_rw [delta]
    simpa [restriction,g] using mask_mul q (fun i b =>
      if (if b then none else some (x i)) = r i then (1:ℝ) else 0)
  simp_rw [inner]
  simp only [fair, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => (1/2:ℝ) * g i b)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have sn (b : Bool) : some b ≠ none := by simp
  have ns (b : Bool) : none ≠ some b := (sn b).symm
  cases hi : r i with
  | none =>
    norm_num [g,hi,sn,DL.rm,DL.star]
    ring
  | some b => cases b <;> norm_num [g,hi,ns,DL.rm,DL.star,DL.bm] <;> ring

/-- Selecting the stars by a mask and filling the remaining coordinates
fairly gives the three-point law used in the switching code. -/
theorem expectation (q : ℝ) (g : Res ι → ℝ) :
    (∑ x, fair ι * ∑ S, mask q S * g (restriction x S)) =
      ∑ r, DL.rlaw q (fun _ => 1/2) r * g r := by
  symm
  simp_rw [← atom q]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_comm]
  simp [mul_ite, ite_mul]

private def stars (r : Res ι) := univ.filter fun i => r i = none

private theorem smaller (R : Rules ι m w) (r : Res ι) (x : Bits ι)
    (h : (batch R r).Nonempty) :
    (stars (override r (batch R r) x)).card < (stars r).card := by
  apply card_lt_card
  constructor
  · intro i hi
    have e := (mem_filter.mp hi).2
    by_cases hm : i ∈ batch R r
    · simp [override, hm] at e
    · exact mem_filter.mpr ⟨mem_univ _, by simpa [override, hm] using e⟩
  · obtain ⟨i,hi⟩ := h
    intro hs
    have e := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,batch_none R r i hi⟩))).2
    simp [override, hi] at e

private def depth (R : Rules ι m w) (r : Res ι) : ℕ :=
  if _hn : (batch R r).Nonempty then
    (batch R r).card + univ.sup (fun x : Bits ι => depth R (override r (batch R r) x))
  else 0
termination_by (stars r).card
decreasing_by exact smaller R r _ _hn

private theorem attained (R : Rules ι m w) (r : Res ι) :
    ∃ x : Bits ι, (batch R r).Nonempty →
      depth R r = (batch R r).card + depth R (override r (batch R r) x) := by
  obtain ⟨x, _, he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Bits ι => depth R (override r (batch R r) x))
  refine ⟨x, fun h => ?_⟩
  rw [depth, dif_pos h, he]

private theorem moment (R : Rules ι m w) (hw : 1 ≤ w) :
    (∑ r, DL.rlaw (1/(128*(w:ℝ))) (fun _ => 1/2) r * (2:ℝ)^(depth R r)) ≤ 2 := by
  let p := fun _ : ι => (1/2 : ℝ)
  have hp (i : ι) : 0 < p i ∧ p i < 1 := by norm_num [p]
  have hex := DL.Switch.exists_code R hw (depth R) (fun r => (attained R r).choose)
    (fun r h => by rw [depth, dif_neg (by simp [h])]) (fun r => (attained R r).choose_spec)
  let E := fun r => (hex r).choose
  let code := fun r => (hex r).choose_spec.choose
  have henc (r : Res ι) : DL.Switch.Enc R hw r (E r) (code r) :=
    (hex r).choose_spec.choose_spec.1
  have hlen (r : Res ι) : (code r).length = depth R r :=
    (hex r).choose_spec.choose_spec.2
  apply DL.aggregate hw p hp E code (depth R) hlen
  · intro r s he ht
    exact (henc r).unique (henc s) he ht
  · intro r
    obtain ⟨S,hc,hS,hO⟩ := (henc r).starSet
    rw [← hlen r, ← hc]
    exact DL.rlaw_le_fixed hw p hp r (E r) S hS hO

omit [Fintype ι] in
/-- Implement a full batch as successive queries. The continuation may
depend on the complete list of answers. -/
private theorem queries {f : Fn ι} {d : ℕ} (A : Finset ι) (x : Bits ι) (S : Finset ι)
    (sub : A ⊆ S)
    (child : ∀ y : Bits ι, (∀ j, j ∉ S → y j = x j) → Easy f y (S \ A) d) :
    Easy f x S (A.card + d) := by
  induction A using Finset.induction_on generalizing x S with
  | empty => simpa using child x (fun _ _ => rfl)
  | @insert i A hi ih =>
    have his : i ∈ S := sub (mem_insert_self _ _)
    rw [card_insert_of_notMem hi, Nat.succ_add]
    apply Easy.query i his
    intro v
    apply ih
    · intro j hj
      exact mem_erase.mpr ⟨fun h => hi (h ▸ hj), sub (mem_insert_of_mem hj)⟩
    · intro y hy
      rw [erase_sdiff_comm, ← sdiff_insert]
      apply child
      intro j hj
      have hne : j ≠ i := fun e => hj (e.symm ▸ his)
      simpa [setBit,hne] using hy j (fun h => hj (mem_erase.mp h).2)

omit [Fintype ι] in
private theorem restrict_after (x y : Bits ι) (S A : Finset ι) (hy : ∀ i, i ∉ S → y i = x i) :
    restriction y (S \ A) = override (restriction x S) A y := by
  funext i
  by_cases ha : i ∈ A
  · simp [restriction,override,ha]
  by_cases hs : i ∈ S
  · simp [restriction,override,ha,hs]
  · simp [restriction,override,ha,hs,hy i hs]

private theorem tree (R : Rules ι m w) (label : Fin m → ℝ) {f : Fn ι}
    (hf : ∀ x, f x = label (R.win x)) (x : Bits ι) (S : Finset ι) (t : ℕ)
    (ht : depth R (restriction x S) ≤ t) : Easy f x S t := by
  induction t using Nat.strong_induction_on generalizing x S
  rename_i t ih
  let r := restriction x S
  let A := batch R r
  by_cases hn : A.Nonempty
  · have sub : A ⊆ S := by
      intro i hi
      by_contra ho
      have h := batch_none R r i hi
      simp [r,restriction,ho] at h
    let D := univ.sup (fun y : Bits ι => depth R (override r A y))
    have hsum : A.card + D ≤ t := by
      change depth R r ≤ t at ht
      rw [depth, dif_pos hn] at ht
      exact ht
    have hcard := card_pos.mpr hn
    have hh : A.card + (t-A.card) = t := by omega
    have htree : Easy f x S (A.card + (t-A.card)) := by
      apply queries A x S sub
      intro y hy
      apply ih (t-A.card) (by omega) y
      rw [restrict_after x y S A hy]
      have hle : depth R (override r A y) ≤ D :=
        Finset.le_sup (f := fun z : Bits ι => depth R (override r A z)) (mem_univ y)
      exact hle.trans (by omega)
    rwa [hh] at htree
  · have he : batch R r = ∅ := not_nonempty_iff_eq_empty.mp hn
    have wins (y : Bits ι) (hy : ∀ i, i ∉ S → y i = x i) : R.win y = DL.nextRule R r := by
      have heq : DL.fill r y = y := by
        funext i
        by_cases hi : i ∈ S
        · simp [r,restriction,DL.fill,hi]
        · simp [r,restriction,DL.fill,hi,hy i hi]
      simpa only [heq] using DL.next_constant R r he y
    apply Easy.leaf
    intro y hy
    rw [hf,hf,wins y hy,wins x (fun _ _ => rfl)]

private theorem bound (R : Rules ι m w) (label : Fin m → ℝ) {f : Fn ι}
    (hf : ∀ x, f x = label (R.win x)) (x : Bits ι) (S : Finset ι) (t : ℕ) :
    bad f t x S ≤ (2:ℝ)^(depth R (restriction x S)) * (1/2:ℝ)^t := by
  by_cases ht : depth R (restriction x S) ≤ t
  · rw [bad, if_pos (tree R label hf x S t ht)]
    positivity
  calc
    _ ≤ 1 := by unfold bad; split <;> norm_num
    _ = (2:ℝ)^t * (1/2:ℝ)^t := by rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

end Scan

/-- The switching tail for the first matching rule with any real labels. -/
theorem switching (R : DL.Rules ι m w) (hw : 1 ≤ w) (label : Fin m → ℝ)
    {f : Fn ι} (hf : ∀ x, f x = label (R.win x)) (t : ℕ) :
    (∑ x, fair ι * ∑ S, mask (1/(128*(w:ℝ))) S * bad f t x S) ≤
      2 * (1/2:ℝ)^t := by
  let q := 1/(128*(w:ℝ))
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hq : 0 ≤ q := by unfold q; positivity
  have hu : q ≤ 1 := by
    unfold q
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  let g := fun r => (2:ℝ)^(Scan.depth R r) * (1/2:ℝ)^t
  calc
    _ ≤ ∑ x, fair ι * ∑ S, mask q S * g (Scan.restriction x S) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
      apply sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left (Scan.bound R label hf x S t) (mask_nn hq hu S)
    _ = ∑ r, DL.rlaw q (fun _ => 1/2) r * g r := Scan.expectation q g
    _ ≤ _ := by
      simp only [g, ← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (Scan.moment R hw) (by positivity)

#print axioms switching

end
end CircuitTransfer
