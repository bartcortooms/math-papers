import HierarchyCancel

/-!
Sign compatibility and total mass for the two-sign selector.
A fresh score can have ties. On its active branch with nonzero
discrepancy it strictly dominates the old score.
-/
namespace Hierarchy.Switch
noncomputable section
open Finset

def packet (w r u a : ℝ) (s : Cube Bool) : ℝ :=
  w * off s + u * t s / 2 - r * |u| * on s / a

lemma correction {a r : ℝ} (ha : 0 < a) (hr : |r| ≤ a / 2) (u : ℝ) :
    |r * |u| / a| ≤ |u|/2 := by
  rw [abs_div, abs_of_pos ha, abs_mul, abs_abs, div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg u)]

lemma balance {u c : ℝ} (hc : |c| ≤ |u|/2) :
    |u/2 - c| + |-u/2 - c| = |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hc ⊢
    obtain ⟨hl, hh⟩ := abs_le.mp hc
    rw [abs_of_nonneg (by linarith : 0 ≤ u / 2 - c),
      abs_of_nonpos (by linarith : -u / 2 - c ≤ 0)]
    ring
  · rw [abs_of_nonpos h] at hc ⊢
    obtain ⟨hl, hh⟩ := abs_le.mp hc
    rw [abs_of_nonpos (by linarith : u / 2 - c ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ -u / 2 - c)]
    ring

lemma packet_mass {w r u a : ℝ} (ha : 0 < a) (hr : |r| ≤ a/2) :
    avg (fun s => |packet w r u a s|) = |w|/2 + |u|/4 := by
  rw [avg_four]
  norm_num [packet, off, on, t, bit]
  linarith only [balance (correction ha hr u)]

lemma active {p h b c : ℝ} (hu : |b| ≤ 1) (hc : |c| ≤ |b|/2)
    (hs : b ≠ 0 → 0 < h*b) (hd : b ≠ 0 → |p| < |h|) :
    |b/2 - c| ≤ 1 ∧ (b/2 - c ≠ 0 → 0 < (p+h)*(b/2-c)) := by
  constructor
  · have hh := abs_sub (b/2) c
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    linarith only [hh, hu, hc]
  · intro hn
    have hb : b ≠ 0 := by
      intro hz
      have hz' : c = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hz] using hc)
        (abs_nonneg _))
      exact hn (by rw [hz, hz']; ring)
    rcases mul_pos_iff.mp (hs hb) with ⟨hh,hb'⟩ | ⟨hh,hb'⟩
    · have hp := hd hb
      rw [abs_of_pos hh] at hp
      rw [abs_of_pos hb'] at hc
      exact mul_pos (by linarith only [(abs_lt.mp hp).1])
        (lt_of_le_of_ne (by linarith only [(abs_le.mp hc).2]) (Ne.symm hn))
    · have hp := hd hb
      rw [abs_of_neg hh] at hp
      rw [abs_of_neg hb'] at hc
      exact mul_pos_of_neg_of_neg (by linarith only [(abs_lt.mp hp).2])
        (lt_of_le_of_ne (by linarith only [(abs_le.mp hc).1]) hn)

lemma orient {p w h u r a M : ℝ} (s : Cube Bool)
    (hw : |w| ≤ 1 ∧ (w ≠ 0 → 0 < p*w)) (hu : |u| ≤ 1 ∧ (u ≠ 0 → 0 < h*u))
    (ha : 0 < a) (hr : |r| ≤ a/2) (hm : 0 < M) (hdom : u ≠ 0 → |p| < M * |h|) :
    |packet w r u a s| ≤ 1 ∧
      (packet w r u a s ≠ 0 → 0 < (p + M * (h * t s)) * packet w r u a s) := by
  rcases t_cases s with ht | ht | ht
  · simpa [packet, off, on, ht] using hw
  · have hh := active (p:=p) (h:=M*h) hu.1 (correction ha hr u)
      (fun hne => by rw [mul_assoc]; exact mul_pos hm (hu.2 hne))
      (fun hne => by rw [abs_mul, abs_of_pos hm]; exact hdom hne)
    simpa [packet, off, on, ht] using hh
  · have hh := active (p:=p) (h:=M*(-h)) (b:= -u) (by rw [abs_neg]; exact hu.1)
      (show |r * |u| / a| ≤ |-u|/2 from by rw [abs_neg]; exact correction ha hr u)
      (fun hne => by rw [mul_assoc, neg_mul_neg]; exact mul_pos hm (hu.2 (neg_ne_zero.mp hne)))
      (fun hne => by rw [abs_mul, abs_of_pos hm, abs_neg]; exact hdom (neg_ne_zero.mp hne))
    simpa [packet, off, on, ht] using hh

end
end Hierarchy.Switch
