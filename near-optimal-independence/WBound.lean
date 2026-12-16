import WBasic
import WApprox
import WJoint
import WHigh
import WMoment
import WNumeric
import WMax
import WPost

/-! Simultaneous estimates on the signed-grid coefficients.
We prove the bound for any selector, which may depend on all input bits. -/
namespace Witness
open Finset
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {W L k r : ℕ}
    {δ α η : ℝ} {P : Fn ι}

/-- The two sources of error are each paid once at the moment level.
The union over children occurs later. -/
theorem one_power (G : Grid W) (hk : k ≤ W) (h1 : 1 ≤ k) (hl : k ≤ L)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) {f : Fn ι}
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hj : Joint P f L)
    (hr : Restricted f L W α η)
    {p q : ℝ} (hp0 : 0 ≤ p) (hpu : p ≤ 1) (hp' : p ≤ 2*η*L/W)
    (hq : 0 ≤ q) (hqu : q ≤ 1) (he : p*q = δ)
    (hcost : (⌊α*L⌋₊:ℝ)*(2*q) ≤ Real.exp (-(10+1))*k) :
    (∑ x, P x * B G k δ f x ^ (hp L k)) ≤
      3 * 4^(hp L k) * Real.exp (-10 * (k:ℝ))^(hp L k) := by
  obtain ⟨hh, hhl, _, hkh⟩ := hp_bounds h1 hl
  have ht := bad_power hh h1 f hp0 hpu hq hqu
    (choose_exp _ k (c := 10) (by positivity) hcost) (hr p hp0 hp')
  rw [he] at ht
  have hc : Real.exp (-200 * (L:ℝ)) ≤ Real.exp (-10 * (k:ℝ))^(hp L k) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hb : (k:ℝ) * (hp L k:ℝ) ≤ 2*L := by exact_mod_cast hkh
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hb : (∑ x, fair ι * (B G k δ f x)^(hp L k)) ≤
      4^(hp L k) * (Real.exp (-10 * (k:ℝ))^(hp L k) + Real.exp (-200 * (L:ℝ))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (4:ℝ)^(hp L k)))
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm (4^(hp L k)), ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (B_nn G k hd hu f x) (B_bad grid_vanish G hk h1 hd hu hf x) _) (fair_nn ι)
  refine (joint_power G hd hu hj hk (ker_le G hk) hh hhl).trans ?_
  have he' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (4:ℝ)^(hp L k))
  linarith only [hb, he']

/-- Pass to real approximants at the second moment only. -/
theorem lift_selected (G : Grid W) (hk : k ≤ W) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hN : (Fintype.card I : ℝ) ≤ Real.exp (2 * L)) (hP : ∀ x, 0 ≤ P x)
    {f g : I → Fn ι} (ha : ∀ i, Approx P (f i) (g i) L)
    (sel : Bits ι → I) {t : ℝ} (ht : Real.exp (-398 * (L:ℝ)) ≤ t)
    (hf : (∑ x, P x * B G k δ (f (sel x)) x) ≤ 12*t) :
    (∑ x, P x * B G k δ (g (sel x)) x) ≤ 64*t := by
  let E (i : I) (y : Bits ι) := g i y - f i y
  have he : (∑ x, P x * B G k δ (E (sel x)) x) ≤ 4*t := by
    refine (select_sum hP (fun i => B G k δ (E i)) (fun i => B_nn G k hd hu _)
      (fun i => B_approx G hk hd hu hP (ha i)) sel).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by norm_num)
    refine (mul_le_mul_of_nonneg_right hN (sq_nonneg _)).trans_eq ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ x, (2*(P x * B G k δ (f (sel x)) x) + 2*(P x * B G k δ (E (sel x)) x)) := by
      refine sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_left (B_split G k hd hu (f (sel x)) (g (sel x)) x)
        (hP x)).trans_eq ?_
      dsimp [E]
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hf, he, (Real.exp_pos _).le.trans ht]

theorem selected (G : Grid W) (hk : k ≤ W) (hr : 1 ≤ r)
    (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hcost : (W:ℝ)*δ ≤ Real.exp (-(10+1))*r)
    (hthin : r ≤ L → ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p ≤ 2*η*L/W ∧ 0 ≤ q ∧ q ≤ 1 ∧ p*q = δ ∧
      (⌊α*L⌋₊:ℝ)*(2*q) ≤ Real.exp (-(10+1))*r)
    (hN : (Fintype.card I : ℝ) ≤ Real.exp (2 * L)) (hP : ∀ x, 0 ≤ P x)
    (htotal : ∑ x, P x = 1) (hm : Match P (2*W))
    (f g : I → Fn ι) (hf : ∀ i x, f i x = 0 ∨ f i x = 1) (hg : ∀ i, low (g i) W)
    (ha : ∀ i, Approx P (f i) (g i) L) (hj : ∀ i, Joint P (f i) L)
    (he : ∀ i, Restricted (f i) L W α η) (sel : Bits ι → I) :
    (∑ x, P x * B G k δ (g (sel x)) x) ≤
      if k < r then 64 else 64 * (1/512:ℝ)^k := by
  split
  · rw [← mul_one (64:ℝ)]
    apply lift_selected G hk hd hu hN hP ha sel
    · exact Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) L])
    calc
      _ ≤ ∑ x, P x * 4 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (B_le G hk hd hu (hf (sel x)) x) (hP x)
      _ ≤ _ := by rw [← sum_mul, htotal]; norm_num
  rename_i hkr
  have hrk := le_of_not_gt hkr
  have hbudget := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ k by exact_mod_cast hrk)
    (Real.exp_pos (-(10+1))).le
  by_cases hkl : k ≤ L
  · apply lift_selected G hk hd hu hN hP ha sel
    · refine le_trans ?_ (decay k)
      rw [Real.exp_le_exp]
      linarith [show (k:ℝ) ≤ L by exact_mod_cast hkl, Nat.cast_nonneg (α := ℝ) L]
    obtain ⟨p,q,hp0,hpu,hp',hq,hqu,heq,hc⟩ := hthin (hrk.trans hkl)
    obtain ⟨hh,_,hl,_⟩ := hp_bounds (hr.trans hrk) hkl
    exact select_moment hP (fun i => B G k δ (f i)) (fun i => B_nn G k hd hu _)
      (fun i => one_power G hk (hr.trans hrk) hkl hd hu (hf i) (hj i) (he i)
        hp0 hpu hp' hq hqu heq (hc.trans hbudget))
      hh (by positivity) (pay_moment hN hh hl)
      (fun t ht => jensen_pow P t hP htotal ht _) sel
  · have hh (i : I) : (∑ x, P x * B G k δ (g i) x) ≤ 16 * Real.exp (-10 * (k:ℝ)) := by
      refine (high_B grid_vanish G hd hu hm (hg i)
        (approx_fourier hP htotal hm (hf i) (hg i) (ha i)) hk).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (choose_exp W k hd (hcost.trans hbudget)) (by norm_num)
    refine (select_sum hP (fun i => B G k δ (g i)) (fun i => B_nn G k hd hu _) hh sel).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (by norm_num) (pay_children hN (le_of_not_ge hkl)) (by positivity)
      (by norm_num)

#print axioms selected
end Witness
