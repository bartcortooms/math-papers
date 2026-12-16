import ExpectedNear
import UAckLower
import UDense

/-! The exact mass at the first composition is at least one half.
At the last composition the residual has a spare factor of two. -/
namespace Hierarchy
noncomputable section
open Chow.Deg

theorem Strong.weaken {d : ℕ} {μ ν δ e : ℝ} (h : Strong d μ δ)
    (hm : ν ≤ μ) (hr : δ ≤ e) : Strong d ν e := by
  obtain ⟨ι, _, _, p, D, R, hp, ha, he, hh, hb⟩ := h
  exact ⟨ι, inferInstance, inferInstance, p, D, R, hp, ha, he,
    hm.trans hh, fun x => (hb x).trans hr⟩

theorem Strong.precision {d k n : ℕ} {μ : ℝ} (h : Strong d μ (eps n / 4))
    (hk : k ≤ n) : Strong d μ (eps k / 4) :=
  h.weaken le_rfl (div_le_div_of_nonneg_right (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ (by norm_num) hk)) (by norm_num))

namespace Endpoint

private theorem next (cp : StrongComposition) {d k n : ℕ} {μ : ℝ}
    (old : Strong (d+1) μ (eps k/2)) (fresh : Witness d k n) :
    Strong (d+1) (μ/2 + eps k/4) (eps n/4) := by
  have ha : 0 < eps k := by unfold eps; positivity
  have h := cp d μ _ (eps k) (eps n/2) (1/2) old fresh ha
    le_rfl (by norm_num) (by linarith)
  exact h.weaken (by linarith) (by linarith)

theorem one (cp : StrongComposition) (r : ℕ) (hr : 28*65539 ≤ r+2) :
    Strong (r+2) (eps 1) (eps (bits r (start r))/4) := by
  have hold := strong_dense tilt_base tensor 65538 (r+2) hr
  have hnew := Uniform.supply_all linear lift_witness compose r 0
  rw [Nat.add_zero, Nat.add_zero] at hnew
  have h := next cp hold hnew
  exact h.weaken (by rw [show eps 1 = 1/2 by norm_num [eps]]; linarith) le_rfl

theorem iterate (cp : StrongComposition) (r : ℕ) (hr : 28*65539 ≤ r+2)
    (j : ℕ) :
    Strong (r+2) (eps (j+1)) (eps ((bits r)^[j+1] (start r))/4) := by
  induction j with
  | zero =>
    rw [Function.iterate_one]
    exact one cp r hr
  | succ j ih =>
    let k := (bits r)^[j+1] (start r)
    have hstart (i : ℕ) : start r ≤ (bits r)^[i] (start r) := by
      induction i with
      | zero => exact le_rfl
      | succ i hi =>
        rw [Function.iterate_succ_apply']
        have := bits_growth r _ hi
        omega
    have hu := Uniform.original linear (Uniform.supply_all linear lift_witness compose r)
      (hstart (j+1))
    have hpos : 0 < eps k := by unfold eps; positivity
    have ho : Strong (r+2) (eps (j+1)) (eps k/2) := ih.weaken le_rfl (by linarith)
    have hh := next cp ho hu
    rw [Function.iterate_succ_apply']
    apply hh.weaken _ le_rfl
    rw [show eps (j+1+1) = eps (j+1)/2 by rw [eps, eps, pow_succ, div_div]]
    exact le_add_of_nonneg_right (by positivity)

theorem start_precision (cp : StrongComposition) (d : ℕ) (hd : 28*65539 ≤ d) :
    Strong d (eps 1) (eps (ack (d+1) 0)/4) := by
  obtain ⟨r,rfl⟩ := show ∃ r : ℕ, d = r+2 from ⟨d-2, by omega⟩
  apply (one cp r hd).precision
  rw [ack_succ_zero]
  have h := bits_ack_lower r 0
  rw [Nat.add_zero (start r)] at h
  exact (Nat.le_add_left _ _).trans h

end Endpoint
open Endpoint

theorem endpoint_lower_of (cp : StrongComposition) (finish : StrongConclusion) :
    EndpointLower := by
  intro d L hd
  have h : Strong d (eps (L+1)) (eps (ack (d+1) L)/4) := by
    cases L with
    | zero => exact start_precision cp d hd
    | succ j =>
      obtain ⟨r,rfl⟩ := show ∃ r : ℕ, d = r+2 from ⟨d-2, by omega⟩
      apply (Endpoint.iterate cp r hd (j+1)).precision
      have hh := bits_ack_lower (r+1) j
      rw [bits, show start (r+1)+j-(start r+1)=j+2 by unfold start; omega] at hh
      exact (Nat.le_add_left _ _).trans hh
  obtain ⟨ι, _, _, p, g, hp, hg, hm, he⟩ := finish _ _ _ h
  refine ⟨ι, inferInstance, inferInstance, p, g, hp, hg, ?_, he⟩
  rw [show 2*eps (L+1) = 1/(2:ℝ)^L by rw [eps,pow_succ]; ring] at hm
  exact hm

#print axioms Hierarchy.endpoint_lower_of
end
end Hierarchy

