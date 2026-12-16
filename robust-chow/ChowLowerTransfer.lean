import ChowLowerTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetrize the multiset across the origin and use its normalized mass
as the amount by which to change the threshold. Only inputs in the support
and their antipodes are changed. -/
namespace Chow.Lower
noncomputable section
open Finset
variable {ι : Type}

private def antipode (x : Cube ι) : Cube ι := fun i => !(x i)

private lemma antipode_bij : Function.Bijective (antipode (ι := ι)) := by
  apply Function.Involutive.bijective
  intro x
  funext i
  simp [antipode]

private lemma bit_anti (x : Cube ι) (i : ι) :
    bit (antipode x i) = -bit (x i) := by
  cases h : x i <;> simp [bit, zi, antipode, h]

variable [Fintype ι]

private lemma lin_anti (a : ι → ℝ) (x : Cube ι) :
    lin a (antipode x) = -lin a x := by
  simp only [lin, bit_anti, mul_neg, sum_neg_distrib]

private lemma bounded_point (t p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 2) (hq' : q ≤ 2) (hp₀ : t ≤ 0 → p = 0) (hq₀ : 0 ≤ t → q = 0) :
    |sgn t - (p - q)| ≤ 1 ∧ |p - q| = p + q := by
  by_cases ht : t < 0
  · rw [sgn, if_pos ht, hp₀ ht.le, zero_sub, abs_neg, abs_of_nonneg hq, zero_add]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩
  · rw [sgn, if_neg ht, hq₀ (le_of_not_gt ht), sub_zero, abs_of_nonneg hp, add_zero]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩

variable [DecidableEq ι]

private lemma symmetrize (a : ι → ℝ) (c : Cube ι → ℕ) (y : ι → ℝ)
    (hc : Certified a c y) (C : ℝ) (hC : 0 < C) (ht : ∑ x, (c x : ℝ) = C) :
    ∃ g : Cube ι → ℝ, (∀ x, |g x| ≤ 1) ∧
      let D := fun x => sgn (lin a x) - g x
      (∑ x, D x) = 0 ∧ (∑ x, |D x|) = 4 ∧
      ∀ i, (∑ x, D x * bit (x i)) = (4 / C) * y i := by
  let w := fun x => (2 / C) * (c x : ℝ)
  have hw (x) : 0 ≤ w x := by unfold w; positivity
  have hwSum : ∑ x, w x = 2 := by
    unfold w
    rw [← mul_sum, ht, div_mul_cancel₀ _ hC.ne']
  have hw' (x) : w x ≤ 2 :=
    (single_le_sum (fun z _ => hw z) (mem_univ x)).trans_eq hwSum
  have hw₀ (x) (hx : lin a x ≤ 0) : w x = 0 := by
    have hz : c x = 0 := by_contra fun h => (not_lt_of_ge hx) (hc.1 x h)
    simp [w,hz]
  have hpt (x : Cube ι) := bounded_point (lin a x) _ _ (hw x) (hw (antipode x))
    (hw' x) (hw' (antipode x)) (hw₀ x)
    (fun hx => hw₀ _ (by rw [lin_anti]; exact neg_nonpos.mpr hx))
  refine ⟨fun x => sgn (lin a x) - (w x - w (antipode x)), fun x => (hpt x).1, ?_⟩
  simp only [sub_sub_cancel, fun x => (hpt x).2, sum_sub_distrib,
    sum_add_distrib, antipode_bij.sum_comp w, hwSum]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro i
  have ha := antipode_bij.sum_comp (fun x => w x * bit (x i))
  simp only [bit_anti, mul_neg, sum_neg_distrib] at ha
  have he : ∑ x, w x * bit (x i) = (2 / C) * y i := by
    simp only [w, mul_assoc, ← mul_sum, hc.2 i]
  simp only [sub_mul, sum_sub_distrib]
  rw [neg_eq_iff_eq_neg.mp ha, he]
  ring

private lemma estimate (A M N C : ℝ) (hM : 0 ≤ M) (hN : 0 < N) (hC : 0 < C)
    (h : A ≤ N^4 * C^2) :
    A * (M * (4 / C / N)^2) ≤ 16 * M * N^2 := by
  calc
    _ ≤ N^4 * C^2 * (M * (4 / C / N)^2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

theorem lower_chow : Obstruction → LowerChow := by
  intro obs k hk
  obtain ⟨a,c,y,hc,hy,h⟩ := obs k hk
  let C := (↑(∑ x, c x) : ℝ)
  have h' : (2:ℝ)^(k*2^k) ≤ (2:ℝ)^(4*2^k) * C^2 := by
    unfold C
    exact_mod_cast h
  have hC : 0 < C := by
    have hnn : 0 ≤ C := by unfold C; positivity
    rcases hnn.eq_or_lt with he|hl
    · rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero] at h'
      exact False.elim ((not_lt_of_ge h') (by positivity))
    · exact hl
  obtain ⟨g,hg,hg'⟩ := symmetrize a c y hc C hC (by simp [C])
  refine ⟨a,g,hg,?_⟩
  let D := fun x => sgn (lin a x) - g x
  obtain ⟨h0,h4,hi⟩ := hg'
  have hm : (Fintype.card (Addr k) : ℝ) = (2:ℝ)^k := by
    simp [Addr, Cube]
  have hn : (Fintype.card (Cube (Addr k)) : ℝ) = (2:ℝ)^(2^k) := by
    simp [Addr, Cube]
  have he : energy (corr D) = (2:ℝ)^k * (4 / C / (2:ℝ)^(2^k))^2 := by
    have ei (i) : (corr D i)^2 = (4 / C / (2:ℝ)^(2^k))^2 := by
      rw [corr, avg, hi i, hn, ← sq_abs, abs_div, abs_mul, hy i, mul_one, ← abs_div, sq_abs]
    simp only [energy, ei, sum_const, card_univ, nsmul_eq_mul, hm]
  change 4 ≤ (2:ℝ)^(2^k) * avg (fun x => |D x|) ∧
    (2:ℝ)^(k*2^k) * ((avg D)^2 + energy (corr D)) ≤ _
  constructor
  · rw [avg,h4,hn,mul_div_cancel₀ _ (by positivity)]
  · rw [avg,h0,zero_div,zero_pow (by decide : 2 ≠ 0),zero_add,he,
      Nat.mul_comm 2 (2^k), pow_mul (2:ℝ) (2^k) 2]
    rw [Nat.mul_comm 4 (2^k), pow_mul (2:ℝ) (2^k) 4] at h'
    exact estimate _ _ _ _ (by positivity) (by positivity) hC h'

#print axioms lower_chow
end
end Chow.Lower
