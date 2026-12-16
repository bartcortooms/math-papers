import HierarchyTarget
import HierarchyBessel
import HierarchyRows
import ExactWhole
import ExactPower
import ExactGlue

/-!
The degree-one witness. The signed difference of a row distribution and
its antipodal image is aligned with the separating score. The sum of the
singleton Fourier terms matches its low moments and is uniformly small.
-/
namespace Hierarchy
noncomputable section
open Finset
namespace LinearProof

private theorem precision (L C : ℕ) (hL : 65536 ≤ L) (hc : 1 ≤ C)
    (hmass : L^L ≤ 2^(8*L) * C^2) :
    (L:ℝ) * (2 / (C:ℝ) / (2:ℝ)^L) ≤ eps (bits 0 L) / 2 := by
  have hlog : 10 ≤ Nat.log 2 L :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have he : 8*L + (bits 0 L + L)*2 ≤ Nat.log 2 L * L := by
    have hmul := Nat.mul_sub_left_distrib L (Nat.log 2 L) 10
    have hsub := Nat.mul_le_mul_left L hlog
    rw [bits, hmul, Nat.mul_comm (Nat.log 2 L) L]
    omega
  have hlarge : 2^(bits 0 L + L) ≤ C := by
    have hh : 2^(8*L) * (2^(bits 0 L + L))^2 ≤ 2^(8*L) * C^2 := by
      calc
        _ = 2^(8*L + (bits 0 L + L)*2) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2^(Nat.log 2 L * L) := Nat.pow_le_pow_right (by decide) he
        _ ≤ L^L := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
        _ ≤ _ := hmass
    exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
      (le_of_mul_le_mul_left hh (by positivity))
  have hs : (4:ℝ) * L ≤ 2^L * 2^L := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hu : (2:ℝ)^(bits 0 L) * 2^L ≤ C := by rw [← pow_add]; exact_mod_cast hlarge
  have hp : (0:ℝ) < C := by exact_mod_cast hc
  unfold eps
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 2^(bits 0 L) by positivity),
    mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 2^L by positivity)]

private lemma bit_eq (u : Bool) : Chow.bit u = bit u := by
  cases u <;> simp [Chow.bit, Chow.zi, bit]

private lemma bit_abs (u : Bool) : |bit u| = 1 := by
  cases u <;> simp [bit]

variable {ι α : Type}

private def flip (u : Cube ι) : Cube ι := fun i => !(u i)

private lemma flip_bij : Function.Bijective (flip (ι := ι)) := by
  apply Function.Involutive.bijective
  intro u
  funext i
  simp [flip]

private lemma flip_bit (u : Cube ι) (i : ι) : bit (flip u i) = -bit (u i) := by
  cases h : u i <;> simp [flip, bit, h]

private lemma homogeneous_sum (a : ι → ℝ) (S : Finset ι) :
    Homogeneous 1 (fun u => ∑ i ∈ S, a i * chi {i} u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Homogeneous.zero (d := 1) (ι := ι))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact .add (.scale (a i) (.term {i} (by simp))) ih

variable [Fintype ι]

private lemma homogeneous_lin (a : ι → ℝ) : Homogeneous 1 (Chow.lin a) := by
  change Homogeneous 1 (fun u => ∑ i, a i * Chow.bit (u i))
  simpa only [bit_eq, chi, prod_singleton] using homogeneous_sum a univ

private lemma flip_lin (a : ι → ℝ) (u : Cube ι) : Chow.lin a (flip u) = -Chow.lin a u := by
  simp only [Chow.lin, bit_eq, flip_bit, mul_neg, sum_neg_distrib]

variable [DecidableEq ι] [Fintype α]

private def wt (x : α → Cube ι) (u : Cube ι) : ℝ :=
  (∑ i, if x i = u then (1:ℝ) else 0) / (Fintype.card α:ℝ)

omit [DecidableEq ι] in
private lemma wt_nonneg (x : α → Cube ι) (u : Cube ι) : 0 ≤ wt x u := by
  unfold wt
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

private lemma wt_sum (x : α → Cube ι) (f : Cube ι → ℝ) :
    (∑ u, wt x u * f u) = (∑ i, f (x i)) / (Fintype.card α:ℝ) := by
  simp only [wt, div_mul_eq_mul_div, ← sum_div, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq ι] in
private lemma wt_zero (a : ι → ℝ) (x : α → Cube ι) (hx : Chow.Exact.positiveRows a x)
    (u : Cube ι) (h : Chow.lin a u ≤ 0) : wt x u = 0 := by
  have hn (i : α) : x i ≠ u := fun he => (hx.1 i).not_ge (he.symm ▸ h)
  simp [wt, hn]

private def signed (x : α → Cube ι) (u : Cube ι) : ℝ := wt x u - wt x (flip u)

private lemma alignment (a : ι → ℝ) (x : α → Cube ι) (hx : Chow.Exact.positiveRows a x)
    (hc : 0 < (Fintype.card α:ℝ)) :
    Aligned (Chow.lin a) (signed x) ∧ (∑ u, |signed x u|) = 2 := by
  have htot : ∑ u, wt x u = 1 := by
    simpa [hc.ne'] using wt_sum x (fun _ => 1)
  have hle (u : Cube ι) : wt x u ≤ 1 :=
    (single_le_sum (fun z _ => wt_nonneg x z) (mem_univ u)).trans_eq htot
  have hpt (u : Cube ι) : (|signed x u| ≤ 1 ∧
      (signed x u ≠ 0 → 0 < Chow.lin a u * signed x u)) ∧
      |signed x u| = wt x u + wt x (flip u) := by
    rcases lt_trichotomy (Chow.lin a u) 0 with hn | hz | hp
    · rw [signed, wt_zero a x hx u hn.le, zero_sub, abs_neg, abs_of_nonneg (wt_nonneg _ _),
        zero_add]
      refine ⟨⟨hle _, fun h => ?_⟩, rfl⟩
      exact mul_pos_of_neg_of_neg hn (lt_of_le_of_ne (neg_nonpos.mpr (wt_nonneg _ _)) h)
    · have h := wt_zero a x hx (flip u) (by rw [flip_lin, hz, neg_zero])
      simp [signed, wt_zero a x hx u hz.le, h]
    · have h := wt_zero a x hx (flip u) (by rw [flip_lin]; exact neg_nonpos.mpr hp.le)
      rw [signed, h, sub_zero, abs_of_nonneg (wt_nonneg _ _), add_zero]
      exact ⟨⟨hle _, fun hne => mul_pos hp (lt_of_le_of_ne (wt_nonneg _ _) hne.symm)⟩, rfl⟩
  refine ⟨fun u => (hpt u).1, ?_⟩
  simp only [fun u => (hpt u).2, sum_add_distrib, flip_bij.sum_comp (wt x), htot]
  norm_num

private lemma empty_moment (x : α → Cube ι) : moment (signed x) ∅ = 0 := by
  simp only [moment, avg, chi, prod_empty, mul_one, signed, sum_sub_distrib,
    flip_bij.sum_comp (wt x), sub_self, zero_div]

private lemma first_moment (a : ι → ℝ) (x : α → Cube ι) (hx : Chow.Exact.positiveRows a x)
    (i : ι) : |moment (signed x) {i}| =
      2 / (Fintype.card α:ℝ) / (2:ℝ)^(Fintype.card ι) := by
  have h := flip_bij.sum_comp (fun u => wt x u * bit (u i))
  simp only [flip_bit, mul_neg, sum_neg_distrib] at h
  have he : |∑ j, bit (x j i)| = 1 := by simpa only [bit_eq] using hx.2 i
  have hc : (Fintype.card (Cube ι):ℝ) = 2^(Fintype.card ι) := by simp [Cube]
  simp only [moment, avg, chi, prod_singleton, signed, sub_mul, sum_sub_distrib]
  rw [neg_eq_iff_eq_neg.mp h, sub_neg_eq_add, ← two_mul, wt_sum x (fun u => bit (u i)), hc]
  rw [abs_div, abs_mul, abs_div, he, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity : (0:ℝ) < 2^(Fintype.card ι))]
  norm_num [div_eq_mul_inv]

private def projection (D : Cube ι → ℝ) (u : Cube ι) : ℝ :=
  ∑ i, moment D {i} * chi {i} u

private lemma proj_moment (D : Cube ι → ℝ) (S : Finset ι) :
    moment (projection D) S = ∑ i, moment D {i} * (if {i} = S then 1 else 0) := by
  have hs : moment (projection D) S = ∑ i, moment D {i} * moment (chi {i}) S := by
    rw [moment, avg]
    simp only [projection, sum_mul, mul_assoc]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, mul_div_assoc]
    rfl
  simpa only [orthogonal] using hs

private lemma residual (x : α → Cube ι) : Residual 1 (signed x) (projection (signed x)) := by
  constructor
  · intro S h
    rw [card_eq_zero.mp (show S.card = 0 by omega), empty_moment]
  · intro S h
    rw [proj_moment]
    rcases Nat.eq_zero_or_pos S.card with hz | hp
    · rw [card_eq_zero.mp hz, empty_moment]
      simp
    · obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      simp

private lemma proj_bound (a : ι → ℝ) (x : α → Cube ι) (hx : Chow.Exact.positiveRows a x)
    (u : Cube ι) :
    |projection (signed x) u| ≤
      (Fintype.card ι:ℝ) * (2 / (Fintype.card α:ℝ) / (2:ℝ)^(Fintype.card ι)) := by
  unfold projection
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, first_moment a x hx, chi, prod_singleton, bit_abs, mul_one,
    sum_const, card_univ, nsmul_eq_mul, le_refl]

end LinearProof

open LinearProof in
theorem linear : Linear := by
  intro L hL
  have hl : 65536 ≤ L := by simpa [start] using hL
  obtain ⟨C, hC, hblock, hm⟩ :=
    Chow.Exact.whole_eight (Chow.Exact.power_block Chow.Lower.hierarchy_obstruction)
      (Chow.Exact.glue Chow.Exact.minimize) L (by omega)
  obtain ⟨ι, α, _, _, a, x, hi, hc, hx⟩ := hblock
  classical
  have hp : (0:ℝ) < Fintype.card α := by rw [hc]; exact_mod_cast hC
  obtain ⟨ha, he⟩ := alignment a x hx hp
  refine ⟨ι, inferInstance, inferInstance, Chow.lin a, signed x, projection (signed x),
    homogeneous_lin a, ha, residual x, ?_, ?_⟩
  · have hh : (Fintype.card (Cube ι):ℝ) = 2^L := by simp [Cube, hi]
    rw [avg, he, hh, eps]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · intro u
    apply (proj_bound a x hx u).trans
    rw [hi, hc]
    exact precision L C hl hC hm

#print axioms Hierarchy.linear
end
end Hierarchy
