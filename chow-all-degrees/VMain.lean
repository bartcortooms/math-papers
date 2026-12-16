import VEndpoint
import VBool
import VCompose
import AckMain

/-! A sharper start at every error. Each further degree can be spent
on making the two labels differ almost everywhere. -/
namespace Hierarchy
noncomputable section

theorem endpoint_lower : EndpointLower :=
  endpoint_lower_of strong_composition strong_conclusion

namespace NearProof

private theorem lift {d N : ℕ} {a q : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1/8)
    (old : Strong (d+1) (1-q) q) (fresh : Strong d a (eps N/4)) :
    ∃ b : ℝ, 1/2 ≤ b ∧ b ≤ 1 ∧ 1-b ≤ (1-a)/2 + 3*q/2 ∧
      Strong (d+1) b (eps N/4) := by
  let c := 1-2*q
  have hc : 1/2 ≤ c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  have hδ : q ≤ (1-c)*a := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left ha hq]
  have h := strong_composition d _ _ _ _ c old fresh (by linarith) hc hc' hδ
  refine ⟨(1-q)/2 + c*a/2, ?_, ?_, ?_, h.weaken le_rfl ?_⟩
  · have := mul_le_mul_of_nonneg_left ha (show 0 ≤ c by linarith)
    unfold c at *
    linarith only [this,hq']
  · have := mul_le_mul_of_nonneg_left hu (show 0 ≤ c by linarith)
    linarith only [this,hc',hq]
  · unfold c
    linarith only [mul_le_mul_of_nonneg_left hu hq]
  · exact mul_le_of_le_one_left (by unfold eps; positivity) hc'

private theorem iterate (b s : ℕ) (hb : 28*65539 ≤ b) (hs : 28*(s+3) ≤ b) :
    Strong (b+s) (1-eps s) (eps (ack (b+1) 0)/4) := by
  let q := eps (s+2)/2
  let N := ack (b+1) 0
  have hq : 0 ≤ q := by unfold q eps; positivity
  have he : q = eps s / 8 := by unfold q eps; rw [pow_add]; ring
  have hq' : q ≤ 1/8 := by
    rw [he]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
      (one_le_pow₀ (by norm_num))) (by norm_num)
  have h (i : ℕ) : ∃ a : ℝ, 1/2 ≤ a ∧ a ≤ 1 ∧ 1-a ≤ eps (i+1) + 3*q ∧
      Strong (b+i) a (eps N/4) := by
    induction i with
    | zero =>
      refine ⟨eps 1, ?_, ?_, ?_, Endpoint.start_precision strong_composition b hb⟩
      · norm_num [eps]
      · norm_num [eps]
      · rw [show eps 1 = 1/2 by norm_num [eps]]
        linarith
    | succ i ih =>
      obtain ⟨a,ha,hu,hbound,hx⟩ := ih
      have hold : Strong (b+i+1) (1-q) q :=
        strong_dense tilt_base tensor (s+2) (b+i+1) (by omega)
      obtain ⟨a',ha',hu',hb',hy⟩ := lift ha hu hq hq' hold hx
      refine ⟨a',ha',hu',?_,hy⟩
      rw [show eps (i+1+1) = eps (i+1)/2 by rw [eps,eps,pow_succ,div_div]]
      linarith only [hb', hbound]
  obtain ⟨a,_,_,hm,hh⟩ := h s
  apply hh.weaken _ le_rfl
  rw [show eps (s+1) = eps s/2 by rw [eps,eps,pow_succ,div_div]] at hm
  linarith only [hm, he, hq]

private theorem dominates (m b d : ℕ) (hm : m+1 ≤ b) (hb : 4 ≤ b) (hd : d ≤ 2*b) :
    ack m d ≤ ack (b+1) 0 := by
  obtain ⟨x, rfl⟩ := show ∃ x : ℕ, b = x+2 from ⟨b-2, by omega⟩
  rw [ack_succ_zero (x+2), ack_succ_succ (x+1) 0]
  refine ack_le_ack (by omega) ?_
  rw [ack_succ_zero (x+1), ack_succ_succ x 0]
  have hle := ack_le_ack (show 2 ≤ x by omega) (lt_ack_left (x+1) 0).le
  rw [ack_two] at hle
  omega

end NearProof

theorem near_ack : NearAck := by
  intro b s hb hs
  exact strong_conclusion _ _ _ (NearProof.iterate b s hb hs)

theorem near_primitive : NearPrimitive := by
  intro F hF
  obtain ⟨m, hm⟩ := exists_lt_ack_of_nat_primrec (Primrec.nat_iff.mp hF)
  refine ⟨2*(28*65539+m+1), fun d hd => ?_⟩
  let s := d/30
  let b := d-s
  have hb : 28*65539 ≤ b := by unfold b s; omega
  have h₁ : 28*(s+3) ≤ b := by unfold b s; omega
  have h := near_ack b s hb h₁
  rw [show b+s = d by unfold b s; omega] at h
  have h₂ : F d + 1 ≤ ack (b+1) 0 := (hm d).trans_le
    (NearProof.dominates m b d (by unfold b s; omega) (by omega) (by unfold b s; omega))
  obtain ⟨ι, _, _, p, g, hp, hg, hm', hsq⟩ := h
  exact ⟨ι, inferInstance, inferInstance, p, g, hp, hg, hm', hsq.trans
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h₂)) _)⟩

#print axioms Hierarchy.boolean_lower
#print axioms Hierarchy.no_quasipolynomial
#print axioms Hierarchy.all_degrees
#print axioms Hierarchy.uniform_examples
#print axioms Hierarchy.diagonal
#print axioms Chow.Q.robust
#print axioms Chow.Deg.upper
#print axioms Chow.Deg.uniform_upper
#print axioms Hierarchy.ack_upper
#print axioms Hierarchy.ack_lower
#print axioms Hierarchy.no_primitive_budget
#print axioms Hierarchy.endpoint_lower
#print axioms Hierarchy.near_ack
#print axioms Hierarchy.near_primitive

end
end Hierarchy

