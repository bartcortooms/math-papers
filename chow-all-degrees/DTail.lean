import DTailTarget
import DPoly
import ChowAnti
import ChowAffine

/-! Start with the affine small-ball estimate and use two copies, the
rectangular estimate, and saturation at each successive degree. -/
namespace Chow.Deg
noncomputable section
open Finset

namespace TailProof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem affine {p : Cube ι → ℝ} (hp : Poly 1 p) (x : Cube ι) :
    p x = mom p ∅ + ∑ i, mom p {i} * bit (x i) := by
  induction hp with
  | zero => simp [mom, avg]
  | term S hs =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simp [mom_chi, chi]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
      simp [mom_chi, chi]
  | add _ _ h₁ h₂ =>
    simp only [mom_add, add_mul, sum_add_distrib]
    rw [h₁, h₂]
    ring
  | scale a _ h =>
    simp only [mom_scale, mul_assoc, ← mul_sum]
    rw [h, mul_add]

private theorem singletons (H : Finset ι) (p : Cube ι → ℝ) :
    tailMass 1 H p = ∑ i ∈ Hᶜ, (mom p {i})^2 := by
  rw [tailMass, ← sum_filter]
  symm
  refine sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    simpa using hij
  · intro S hS
    obtain ⟨hs, hd⟩ := (mem_filter.mp hS).2
    obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    exact ⟨i, by simpa using hd, rfl⟩
  · intro i _
    rfl

private theorem base : HeadAt 1 20 := by
  intro ι _ _ p L hL hp hmass
  let a (i : ι) := mom p {i}
  let b := Affine.weights a (-mom p ∅)
  have habs (y : Cube (Option ι)) : |lin b y| = |p (Affine.project y)| := by
    rw [affine hp, show lin b y = _ from Affine.lin_weights a (-mom p ∅) y,
      abs_mul, sub_neg_eq_add, add_comm, show |bit (y none)| = 1 by
        cases h : y none <;> simp [bit, zi], one_mul]
    rfl
  have hprob : err L ≤ prob (fun y => |lin b y| ≤ 1) := by
    refine hmass.trans_eq ?_
    unfold prob
    conv_lhs => rw [← Affine.avg_project]
    simp only [habs]
  have hall := anti (Option ι) b L hL hprob
  rw [Fintype.sum_option] at hall
  have hs : (∑ i, min ((a i)^2) 1) ≤ (2:ℝ)^(20*L) :=
    (le_add_of_nonneg_left (le_min (sq_nonneg _) zero_le_one)).trans hall
  let H := univ.filter fun i => 1 < (a i)^2
  have part (J : Finset ι) : (∑ i ∈ J, min ((a i)^2) 1) ≤ (2:ℝ)^(20*L) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ =>
      le_min (sq_nonneg _) zero_le_one).trans hs
  refine ⟨H, ?_, ?_⟩
  · have hc : (H.card:ℝ) ≤ (2:ℝ)^(20*L) := by
      calc
        _ = ∑ _i ∈ H, (1:ℝ) := by simp
        _ = ∑ i ∈ H, min ((a i)^2) 1 :=
          sum_congr rfl fun _ hi => (min_eq_right (mem_filter.mp hi).2.le).symm
        _ ≤ _ := part H
    exact_mod_cast hc
  · rw [singletons]
    refine le_trans (sum_le_sum fun i hi => ?_) (part Hᶜ)
    have h : (a i)^2 ≤ 1 := by simpa [H] using hi
    exact le_min le_rfl h

private theorem lower (t : ℕ) : t+1000 ≤ 2^((t+1000)^3) :=
  (Nat.le_self_pow (n := 3) (by decide) (t+1000)).trans (Nat.lt_two_pow_self.le)

private theorem collect (X t : ℕ) : 4*X + 4*X*(6*t+6) = (24*t+28)*X := by ring

/-- The two-copy and saturation costs together increase the exponent by at
most a linear factor, absorbed by the increment in the cubic exponent. -/
private theorem growth (t a b : ℕ) (ha : a ≤ 2^((t+1000)^3)) (hb : b ≤ 100+3*a+t) :
    4*t+4 + b*(6*t+6) ≤ 2^((t+1+1000)^3) := by
  let X := 2^((t+1000)^3)
  have hX : t+1000 ≤ X := lower t
  have h₁ : 4*t+4 ≤ 4*X := by omega
  have h₂ : b ≤ 4*X := by omega
  calc
    _ ≤ 4*X + 4*X*(6*t+6) := Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)
    _ = (24*t+28)*X := collect X t
    _ ≤ 2^(24*t+28)*X := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(24*t+28+(t+1000)^3) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      nlinarith only [Nat.zero_le t, Nat.zero_le (t^2)])

private theorem step (copies : Copies) (rect : Rect) (sat : Saturate)
    (t : ℕ) (ht : 1 ≤ t) (prev : ∃ a : ℕ, a ≤ 2^((t+1000)^3) ∧ HeadAt t a) :
    ∃ a : ℕ, a ≤ 2^((t+1+1000)^3) ∧ HeadAt (t+1) a := by
  obtain ⟨a, ha, head⟩ := prev
  obtain ⟨b, hbound, hb⟩ := copies t a ht head
  refine ⟨4*t+4 + b*(6*t+6), growth t a b ha hbound, ?_⟩
  intro ι _ _ p L hL hp hmass
  obtain ⟨hR, htR, hcross⟩ := hb ι L p hL hp hmass
  let R := 2^(b*L)
  let M := (R:ℝ)^(6*t+6)
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ 2^(b*L) by omega)
  obtain ⟨H, hcard, htail⟩ := sat ι t (mom p) M ht (one_le_pow₀ hr)
    (fun H w hc => rect ι t R _ w ht hR htR (hcross H) hc)
  have h : (2:ℝ)^(4*t+4) * M ≤ (2:ℝ)^((4*t+4 + b*(6*t+6))*L) := by
    unfold M R
    push_cast
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.add_mul, Nat.mul_right_comm b L (6*t+6)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  exact ⟨H, by exact_mod_cast hcard.trans h, htail.trans h⟩

end TailProof

theorem tail_lemma : Copies → Rect → Saturate → TailBound := by
  intro copies rect sat t ht
  change 1 ≤ t at ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨20, (show 20 ≤ 1+1000 by decide).trans (TailProof.lower 1), TailProof.base⟩
  | succ t ht ih => exact TailProof.step copies rect sat t ht ih

#print axioms tail_lemma

end
end Chow.Deg
