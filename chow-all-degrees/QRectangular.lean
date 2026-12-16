import QHeadTarget

/-! A deterministic selection of columns for the rectangular estimate. -/
namespace Chow.Q
noncomputable section
open Finset

namespace RectProof

/-- A set of columns with high weight per exception has total weight at most T.
Indeed, adding one more such column can give at most 2T. This still leaves
at least half the observations, so the assumed bound brings it back to T.
Charge all other columns directly to their exceptions. -/
private theorem select {ι : Type} [DecidableEq ι] (s : Finset ι) (w u : ι → ℝ)
    (T H : ℝ) (ht : 0 < T) (hh : 0 ≤ H) (hu : ∀ j, 0 ≤ u j)
    (hw : ∀ j, w j ≤ T)
    (good : ∀ J : Finset ι, 2 * (∑ j ∈ J, u j) ≤ H → (∑ j ∈ J, w j) ≤ T) :
    H * (∑ j ∈ s, w j) ≤ H * T + 4*T * (∑ j ∈ s, u j) := by
  let P (j : ι) := 4*T * u j ≤ H * w j
  have heavy (J : Finset ι) (hj : ∀ j ∈ J, P j) : (∑ j ∈ J, w j) ≤ T := by
    induction J using Finset.induction_on with
    | empty => rw [sum_empty]; exact ht.le
    | @insert j J hnot ih =>
      have prev := ih (fun i hi => hj i (mem_insert_of_mem hi))
      have step : (∑ i ∈ insert j J, w i) ≤ 2*T := by
        rw [sum_insert hnot, two_mul]
        exact add_le_add (hw j) prev
      have hbudget : 4*T * (∑ i ∈ insert j J, u i) ≤ H * (2*T) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left step hh)
        rw [mul_sum, mul_sum]
        exact sum_le_sum hj
      apply good
      apply (mul_le_mul_iff_right₀ (show 0 < 2*T by positivity)).mp
      linarith only [hbudget]
  have hpart : (∑ j ∈ s, if P j then w j else 0) ≤ T := by
    rw [← sum_filter]
    exact heavy _ (fun j hj => (mem_filter.mp hj).2)
  calc
    _ ≤ H * (∑ j ∈ s, if P j then w j else 0) + 4*T * (∑ j ∈ s, u j) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hu j))
      · rename_i h
        rw [mul_zero, zero_add]
        exact le_of_not_ge h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpart hh) le_rfl

variable {ι : Type} [Fintype ι]
variable (A : ι → ι → ℝ) (G : Finset (Cube ι × Cube ι))

private def bad (z : Cube ι × Cube ι) (j : ι) : ℝ :=
  if 1 < (crossing A z j)^2 then 1 else 0

private theorem bad_nonneg (z : Cube ι × Cube ι) (j : ι) : 0 ≤ bad A z j := by
  unfold bad
  split <;> simp

private def exceptions (j : ι) : ℝ := ∑ z ∈ G, bad A z j

private theorem total {R : ℕ}
    (h : ∀ z ∈ G, (∑ j, min ((crossing A z j)^2) 1) ≤ (R:ℝ)) :
    (∑ j, exceptions A G j) ≤ (G.card:ℝ) * R := by
  unfold exceptions
  rw [sum_comm]
  calc
    _ ≤ ∑ _z ∈ G, (R:ℝ) := by
      refine sum_le_sum fun z hz => le_trans ?_ (h z hz)
      refine sum_le_sum fun j _ => ?_
      unfold bad
      split
      · rename_i hbig
        exact le_min hbig.le le_rfl
      · exact le_min (sq_nonneg _) zero_le_one
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable [DecidableEq ι]

/-- Keep the observations for which no selected column has an exception. -/
private theorem group (vb : VectorBound) {R : ℕ} (hR : 2^30 ≤ R)
    (hG : (Fintype.card (Cube ι):ℝ)^2 ≤ R * (G.card:ℝ))
    (h : ∀ z ∈ G, (∑ j, min ((crossing A z j)^2) 1) ≤ (R:ℝ))
    (w : ι → ι → ℝ) (hc : capacity R A w)
    (J : Finset ι) (hJ : 2 * (∑ j ∈ J, exceptions A G j) ≤ (G.card:ℝ)) :
    (∑ j ∈ J, ∑ i, w i j) ≤ (R:ℝ)^4 := by
  let P (z : Cube ι × Cube ι) := ∀ j ∈ J, (crossing A z j)^2 ≤ 1
  let F := G.filter P
  have cover : (G.card:ℝ) ≤ (F.card:ℝ) + ∑ j ∈ J, exceptions A G j := by
    calc
      _ = ∑ _z ∈ G, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ G, ((if P z then (1:ℝ) else 0) + ∑ j ∈ J, bad A z j) := by
        refine sum_le_sum fun z _ => ?_
        split
        · exact le_add_of_nonneg_right (sum_nonneg fun j _ => bad_nonneg A z j)
        · rename_i hn
          have hex : ∃ j ∈ J, 1 < (crossing A z j)^2 := by
            by_contra! hno
            exact hn hno
          obtain ⟨j, hj, hbig⟩ := hex
          rw [zero_add]
          calc
            (1:ℝ) = bad A z j := (if_pos hbig).symm
            _ ≤ _ := single_le_sum (f := bad A z) (fun i _ => bad_nonneg A z i) hj
      _ = _ := by
        rw [sum_add_distrib, sum_boole, sum_comm]
        rfl
  have mass : (Fintype.card (Cube ι):ℝ)^2 ≤ 2*(R:ℝ)*F.card := by
    have hhalf : (G.card:ℝ) ≤ 2*F.card := by linarith only [cover, hJ]
    refine hG.trans ((mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg R)).trans_eq ?_)
    ring
  have radius (z : Cube ι × Cube ι) (hz : z ∈ F) :
      (∑ j ∈ J, (crossing A z j)^2) ≤ (R:ℝ) := by
    obtain ⟨hzG, hp⟩ := mem_filter.mp hz
    calc
      _ = ∑ j ∈ J, min ((crossing A z j)^2) 1 :=
        sum_congr rfl fun j hj => (min_eq_left (hp j hj)).symm
      _ ≤ ∑ j, min ((crossing A z j)^2) 1 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ J) fun j _ _ =>
          le_min (sq_nonneg _) zero_le_one
      _ ≤ _ := h z hzG
  rw [sum_comm]
  refine le_trans ?_ (vb ι R A J F hR mass radius)
  refine sum_le_sum fun i _ => le_min (sum_le_sum fun j _ => (hc.1 i j).2) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun j _ _ =>
    (hc.1 i j).1).trans (hc.2.1 i)

end RectProof

open RectProof in
theorem rectangular : VectorBound → Rectangular := by
  intro vb ι _ _ R A w hR hcross hc
  obtain ⟨G, hG, h⟩ := hcross
  have hr : (5:ℝ) ≤ R := by exact_mod_cast (show 5 ≤ R by omega)
  have h1 : (1:ℝ) ≤ R := by linarith
  have hpos : (0:ℝ) < R := zero_lt_one.trans_le h1
  have hcard : (0:ℝ) < G.card := by
    have hp : (0:ℝ) < (Fintype.card (Cube ι):ℝ)^2 := by positivity
    exact pos_of_mul_pos_right (hp.trans_le hG) (Nat.cast_nonneg R)
  have col (j : ι) : (∑ i, w i j) ≤ (R:ℝ)^4 := by
    refine (hc.2.2 j).trans ?_
    simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 4)
  have hb : (R:ℝ)^4 + 4*(R:ℝ)^4 * R ≤ (R:ℝ)^6 := by
    calc
      _ = (R:ℝ)^4 * (1 + 4*R) := by ring
      _ ≤ (R:ℝ)^4 * (R:ℝ)^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  rw [sum_comm]
  apply (mul_le_mul_iff_right₀ hcard).mp
  calc
    _ ≤ (G.card:ℝ) * (R:ℝ)^4 + 4*(R:ℝ)^4 * ∑ j, exceptions A G j :=
      select univ (fun j => ∑ i, w i j) (exceptions A G) ((R:ℝ)^4) (G.card:ℝ)
        (by positivity) hcard.le (fun j => sum_nonneg fun z _ => bad_nonneg A z j)
        col (group A G vb hR hG h w hc)
    _ ≤ (G.card:ℝ) * (R:ℝ)^4 + 4*(R:ℝ)^4 * ((G.card:ℝ) * R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (total A G h) (by positivity))
    _ = (G.card:ℝ) * ((R:ℝ)^4 + 4*(R:ℝ)^4 * R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hcard.le

#print axioms rectangular

end
end Chow.Q
