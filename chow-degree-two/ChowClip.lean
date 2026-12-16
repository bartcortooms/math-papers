import ChowTargets
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! Clipping a finite spanning family of linear constraints. -/

namespace Chow
noncomputable section
open Finset

variable {d : ℕ}

private def preserves (K a b : ℝ) : Prop :=
  (|a| ≤ K → b = a) ∧ (K ≤ a → K ≤ b) ∧ (a ≤ -K → b ≤ -K)

private def protectedRows (S : Finset (Vec d)) (u : Row d) (K : ℝ) :=
  S.filter fun y => |eval y u| ≤ K

private lemma mem_protected {S : Finset (Vec d)} {u : Row d} {K : ℝ} {y : Vec d} :
    y ∈ protectedRows S u K ↔ y ∈ S ∧ |eval y u| ≤ K :=
  mem_filter

/-- Choose a feasible point with the largest number of rows in the closed strip. -/
private lemma maximize (S : Finset (Vec d)) (v : Row d) (K : ℝ) :
    ∃ u : Row d, (∀ y ∈ S, preserves K (eval y v) (eval y u)) ∧
      ∀ w : Row d, (∀ y ∈ S, preserves K (eval y v) (eval y w)) →
        (protectedRows S w K).card ≤ (protectedRows S u K).card := by
  classical
  let candidates := S.powerset.filter fun A =>
    ∃ u : Row d, (∀ y ∈ S, preserves K (eval y v) (eval y u)) ∧ A = protectedRows S u K
  have candidate : ∀ u : Row d, (∀ y ∈ S, preserves K (eval y v) (eval y u)) →
      protectedRows S u K ∈ candidates := by
    intro u hu
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), u, hu, rfl⟩
  have hne : candidates.Nonempty :=
    ⟨_, candidate v (fun _ _ => ⟨fun _ => rfl, id, id⟩)⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image candidates card hne
  obtain ⟨u, hu, rfl⟩ := (mem_filter.mp hA).2
  exact ⟨u, hu, fun w hw => hmax _ (candidate w hw)⟩

/-- Of the two step directions, take the one hitting the nearer boundary. -/
private lemma hit_boundary {K a b : ℝ} (hK : 0 < K) (ha : K < |a|) (hb : b ≠ 0) :
    ∃ t : ℝ, |t| = (|a| - K) / |b| ∧ |a + t * b| ≤ K := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    refine ⟨(K - a) / b, ?_, ?_⟩
    · rw [abs_div, abs_of_nonpos (sub_nonpos.mpr ha.le), abs_of_nonneg h, neg_sub]
    · rw [div_mul_cancel₀ _ hb, add_sub_cancel, abs_of_pos hK]
  · rw [abs_of_nonpos h] at ha
    refine ⟨(-K - a) / b, ?_, ?_⟩
    · rw [abs_div, abs_of_nonneg (show 0 ≤ -K - a by linarith), abs_of_nonpos h]
      rw [show -K - a = -a - K by linarith]
    · rw [div_mul_cancel₀ _ hb, add_sub_cancel, abs_neg, abs_of_pos hK]

private lemma keeps_side {K a b δ : ℝ} (hK : 0 < K) (h : preserves K a b)
    (hfar : K < |b|) (hδ : |δ| ≤ |b| - K) : preserves K a (b + δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    exact False.elim (hfar.not_ge (by rwa [h.1 ha]))
  · intro ha
    rw [abs_of_pos (hK.trans_le (h.2.1 ha))] at hδ
    linarith [(abs_le.mp hδ).1]
  · intro ha
    rw [abs_of_nonpos ((h.2.2 ha).trans (neg_nonpos.mpr hK.le))] at hδ
    linarith [(abs_le.mp hδ).2]

private lemma eval_step (y : Vec d) (u z : Row d) (t : ℝ) :
    eval y (fun i => u i + t * z i) = eval y u + t * eval y z := by
  unfold eval
  simp only [mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem clip : Clip := by
  intro d S v K hS hK
  obtain ⟨u, hu, hmax⟩ := maximize S v K
  refine ⟨u, protectedRows S u K, ?_, filter_subset _ _, ?_, ?_, hu⟩
  · intro z hz
    by_contra hne
    -- Move in a direction that keeps all protected evaluations fixed.
    let mobile := S.filter fun y => eval y z ≠ 0
    have hmobile : mobile.Nonempty := by
      by_contra hempty
      exact hne (hS z fun y hy => by
        by_contra hn
        exact hempty ⟨y, mem_filter.mpr ⟨hy, hn⟩⟩)
    have far (y) (hy : y ∈ S) (hn : eval y z ≠ 0) : K < |eval y u| :=
      lt_of_not_ge fun h => hn (hz y (mem_protected.mpr ⟨hy, h⟩))
    -- Every smaller absolute step also leaves the other inequalities feasible.
    let ratio := fun y => (|eval y u| - K) / |eval y z|
    obtain ⟨x, hx, hmin⟩ := exists_min_image mobile ratio hmobile
    obtain ⟨hxs, hxn⟩ := mem_filter.mp hx
    obtain ⟨t, ht, hhit⟩ := hit_boundary hK (far x hxs hxn) hxn
    let w : Row d := fun i => u i + t * z i
    have hw (y) (hy : y ∈ S) : preserves K (eval y v) (eval y w) := by
      rw [show eval y w = _ from eval_step y u z t]
      by_cases hn : eval y z = 0
      · rw [hn, mul_zero, add_zero]
        exact hu y hy
      apply keeps_side hK (hu y hy) (far y hy hn)
      rw [abs_mul, ht]
      exact (le_div_iff₀ (abs_pos.mpr hn)).mp (hmin y (mem_filter.mpr ⟨hy, hn⟩))
    have sub : protectedRows S u K ⊆ protectedRows S w K := by
      intro y hy
      obtain ⟨hys, hyu⟩ := mem_protected.mp hy
      refine mem_protected.mpr ⟨hys, ?_⟩
      rw [show eval y w = _ from eval_step y u z t, hz y hy, mul_zero, add_zero]
      exact hyu
    have enter : x ∈ protectedRows S w K := by
      refine mem_protected.mpr ⟨hxs, ?_⟩
      rw [show eval x w = _ from eval_step x u z t]
      exact hhit
    exact hxn (hz x (eq_of_subset_of_card_le sub (hmax w hw) ▸ enter))
  · intro y hy hnear
    refine mem_protected.mpr ⟨hy, ?_⟩
    rw [(hu y hy).1 hnear]
    exact hnear
  · exact fun _ hy => (mem_protected.mp hy).2

#print axioms clip

end
end Chow
