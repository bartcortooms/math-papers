import UCap

/-! In the diffuse case a full affine frame is available at the first
threshold. In degree three only the mixed monomials remain relevant. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

private def Pay (r a : ℕ) : Prop :=
  ∃ c ≥ 1, ∃ U₀ : ℕ,
    c+U₀ ≤ cutoff (r+1) + 6*a*(r+1+1000)^3 + 10000 ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : ℕ)
    (H K : Finset ι) (p w q e : Cube ι → ℝ),
    U₀ ≤ U → H.card ≤ U → H ⊆ K → Ready H (monos H 1) w (6*U) 0 →
    TailDeg r H q → Stage (r+1) (r-1) (2^(a*(6*U))) K p w q e →
    Test (r+1) p w (nextCost r c U)

private theorem cubic_pay (mixStart : MixedStart) (endc : EndCost 3) (a : ℕ) (ha : 1 ≤ a) :
    Pay 2 a := by
  obtain ⟨c,hc,hcb,run⟩ := endc
  have hpa : 6*a ≤ 6*a*(2+1+1000)^3 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨5*c, by omega, 1000+6*a, by omega, ?_⟩
  intro ι _ _ U H K p w q e hU hH hK hready ht hs
  have huge := (Nat.le_mul_of_pos_left (6*U) ha).trans
    (Nat.lt_two_pow_self (n := a*(6*U))).le
  have hk := mixStart ι H K w U (2^(a*(6*U))+3) hs.weights hK hH
    (by omega) (by omega) hready
  have htest := run ι (2^(a*(6*U))) (U^4) K _ p w q e (by omega) hs
    (cubic_monomials hs.main ht hK) hk
  apply htest.mono
  rw [nextCost, if_pos rfl, Nat.log_pow (by decide : 1 < 2), pow_mul U 5 c]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_left
  have ha' : a * (6*U) ≤ U^2 := by
    rw [← mul_assoc, mul_comm a, sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu : U^2 ≤ U^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 1 ≤ U^4 := Nat.one_le_pow 4 U (by omega)
  have h3 := Nat.mul_le_mul_left (U^4) (show 3 ≤ U by omega)
  rw [show U^5 = U^4 * U from pow_succ _ _]
  omega

private theorem other_pay {r : ℕ} (hr : 3 ≤ r) (inner : InnerCost (r+1) (r-1))
    (a : ℕ) (ha : 1 ≤ a) : Pay r a := by
  obtain ⟨c,_,hcb,B₀,hbb,run⟩ := inner
  have := Nat.mul_le_mul_left (6*a) hcb
  refine ⟨2, by omega, B₀+6*a*c+1, by omega, ?_⟩
  intro ι _ _ U H K p w q e hU _ _ _ _ hs
  have huge := (Nat.le_mul_of_pos_left (6*U) ha).trans
    (Nat.lt_two_pow_self (n := a*(6*U))).le
  apply (run ι _ K p w q e (by omega) hs).mono
  rw [nextCost, if_neg (by omega), ← pow_mul]
  apply bits_mono
  refine Nat.pow_le_pow_right (by decide) ?_
  rw [show a*(6*U)*c = 6*a*c*U by ring, sq]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem increase {r c c' U : ℕ} (h : c ≤ c') (hu : 1 ≤ U) :
    nextCost r c U ≤ nextCost r c' U := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right hu h)
  unfold nextCost
  split
  · exact he
  · exact bits_mono _ he

private theorem growth {r c U : ℕ} (hc : 10 ≤ c) (hu : 1000 ≤ U)
    (hstart : Hierarchy.start (r-1) ≤ U) : U+4 ≤ nextCost r c U := by
  have h : U+4 ≤ 2^(U^c) := by
    have hh : U+4 ≤ U^2 := by nlinarith
    exact (hh.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.lt_two_pow_self).le
  unfold nextCost
  split
  · exact h
  · have hb := Hierarchy.bits_growth (r-1) (2^(U^c)) (by omega)
    omega


theorem outer_step (hp : Hyperplane) (init : Initialize) (aStart : AffineStart)
    (mStart : MixedStart) (full : FullRows) (tune : Tune) (prom : Promote)
    (hend : ∀ d : ℕ, 1 ≤ d → EndCost d)
    (inner : ∀ d t : ℕ, 1 ≤ t → t ≤ d → InnerCost d t)
    (r : ℕ) (hr : 2 ≤ r) : ∃ c ≥ 10, c ≤ 2^((r+1000)^100) ∧ OuterStep r c := by
  obtain ⟨a, ha, hab, promote⟩ := prom (r+1) r hr (by omega)
  obtain ⟨b, hb, hbb, start⟩ := init (r+1) (by omega)
  have pay : Pay r a := by
    rcases hr.eq_or_lt with he | h
    · subst r
      exact cubic_pay mStart (hend 3 (by decide)) a ha
    · exact other_pay h (inner (r+1) (r-1) (by omega) (by omega)) a ha
  obtain ⟨u,_,U₀,hpay,run⟩ := pay
  let c := u + U₀ + b + Hierarchy.start (r-1) + 1000
  have hc : 10 ≤ c := by unfold c; omega
  refine ⟨c,hc,cap_outer hab hbb hpay,?_⟩
  intro j U hU ih ι _ _ p w hpol hw hm
  have hbig := (Nat.lt_two_pow_self (n := c*(j+1))).le.trans hU
  have hcu := (Nat.le_mul_of_pos_right c (Nat.succ_pos j)).trans hbig
  have hU₀ : U₀ ≤ U := by unfold c at hcu; omega
  have hu : 1000 ≤ U := by unfold c at hcu; omega
  by_cases spread : Diffuse w U
  · have hb' : 2^(b*(j+1)) ≤ U := le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold c; omega : b ≤ c))) hU
    obtain ⟨H,p',q,e,he,hs⟩ := start ι j U p w hb' hpol hw hm
    have hg : Generates (r+1) r H (monos H 1) q := by
      simpa only [Nat.add_sub_cancel_left] using (all_monomials hs.main H r)
    have hready := aStart ι H w U hw spread
    let Y := Classical.choice (full ι H (monos H 1) w (6*U) hready)
    have hz : mask w (fun _ => True) = w := by ext; simp [mask]
    have hl : avg (fun x => w x - mask w (fun _ => True) x) ≤ err (4*(6*U)+4) := by
      simp only [hz, sub_self, avg_const, err]
      positivity
    obtain ⟨p'',q',e',he',hh,hgen⟩ :=
      tune ι (r+1) r U (6*U) H _ p' w q e (fun _ => True) Y.S hu (by omega)
        hs hg Y.good hl
    obtain ⟨K,q'',e'',hK,ht,hstep⟩ :=
      promote ι U (6*U) H _ p'' w q' e' _ Y hu (by omega) hh hgen
    rw [hz] at hstep
    have htest := run ι U H K p'' w q'' e'' hU₀ hs.size hK hready ht hstep
    exact (htest.transfer (fun x => (he' x).trans (he x))).mono
      (increase (by unfold c; omega) (by omega))
  · have hj : 2*(j+1)+10 ≤ U := by
      have := Nat.mul_le_mul_right (j+1) (show 12 ≤ c by unfold c; omega)
      omega
    exact (hp (r+1) j U hj ih ι p w hpol hw hm spread).mono
      (growth hc hu (by unfold c at hcu; omega))

#print axioms outer_step
end
end Chow.Deg
