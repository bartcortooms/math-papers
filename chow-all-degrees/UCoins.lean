import UBoolTarget
import HierarchyCube
import HierarchyBessel

/-! Dyadic rounding by successive parity selectors. A block of d+1
fresh signs chooses either a constant or the preceding rounding rule.
Each step halves the one-sided error. -/
namespace Hierarchy
noncomputable section
open Finset Switch
namespace CoinProof

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem moment_const (c : ℝ) (S : Finset κ) :
    moment (fun _ => c) S = c * (if ∅ = S then 1 else 0) := by
  rw [← orthogonal, moment, moment]
  simp only [chi, prod_empty, one_mul, avg, ← mul_sum, mul_div_assoc]

private def select (d : ℕ) (f : Cube κ → ℝ) (c : ℝ) (x : Cube (κ ⊕ Fin (d+1))) : ℝ :=
  (join (fun z => f z + c) (fun _ => 1) x + join (fun z => f z - c) (chi univ) x) / 2

omit [Fintype κ] [DecidableEq κ] in
private theorem select_cases (d : ℕ) (f : Cube κ → ℝ) (c : ℝ) (x : Cube (κ ⊕ Fin (d+1))) :
    select d f c x = f (x ∘ Sum.inl) ∨ select d f c x = c := by
  have ha : |chi univ (x ∘ Sum.inr)| = 1 := by
    rw [chi, abs_prod]
    refine prod_eq_one fun i _ => ?_
    simp only [Function.comp_apply]
    cases h : x (.inr i) <;> simp [bit]
  unfold select join
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with he | he
  · left
    rw [he]
    ring
  · right
    rw [he]
    ring

private theorem select_moment (d : ℕ) (f : Cube κ → ℝ) (c : ℝ)
    (A : Finset κ) (B : Finset (Fin (d+1))) (hb : B.card ≤ d) :
    moment (select d f c) (A.disjSum B) =
      (moment f A + c * (if ∅ = A then 1 else 0)) * (if ∅ = B then 1 else 0) / 2 := by
  have hne : (univ : Finset (Fin (d+1))) ≠ B := by
    intro he
    rw [← he, card_univ, Fintype.card_fin] at hb
    omega
  unfold select
  rw [moment_div, moment_add, moment_join, moment_join, orthogonal, if_neg hne, mul_zero,
    add_zero, moment_add, moment_const, moment_const, one_mul]

private theorem select_mean (d : ℕ) (f : Cube κ → ℝ) (c : ℝ) :
    avg (select d f c) = (avg f + c) / 2 := by
  have h := select_moment d f c ∅ ∅ (Nat.zero_le d)
  simpa [moment_nil] using h

private theorem select_vanish (d : ℕ) (f : Cube κ → ℝ) (c : ℝ)
    (hf : ∀ A : Finset κ, A.Nonempty → A.card ≤ d → moment f A = 0)
    (S : Finset (κ ⊕ Fin (d+1))) (hs : S.Nonempty) (hd : S.card ≤ d) :
    moment (select d f c) S = 0 := by
  obtain ⟨A, B, rfl⟩ : ∃ (A : Finset κ) (B : Finset (Fin (d+1))), S = A.disjSum B :=
    ⟨S.toLeft, S.toRight, toLeft_disjSum_toRight.symm⟩
  rw [card_disjSum] at hd
  rw [select_moment d f c A B (by omega)]
  by_cases hb : ∅ = B
  · have ha : ∅ ≠ A := by
      intro he
      rw [← he, ← hb] at hs
      simp at hs
    rw [hf A (nonempty_iff_ne_empty.mpr ha.symm) (by omega), if_neg ha]
    ring
  · rw [if_neg hb, mul_zero, zero_div]

private theorem build (d n : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : ℝ → Cube κ → ℝ),
      ∀ z : ℝ, 0 ≤ z → z ≤ 2 →
        (∀ y, F z y = 0 ∨ F z y = 2) ∧ z ≤ avg (F z) ∧ avg (F z) ≤ z + 2 / (2:ℝ)^n ∧
        ∀ S : Finset κ, S.Nonempty → S.card ≤ d → moment (F z) S = 0 := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 2, fun z hz hu => ?_⟩
    refine ⟨fun _ => Or.inr rfl, by rw [avg_const]; exact hu, ?_, ?_⟩
    · rw [avg_const, pow_zero, div_one]
      linarith
    · intro S hs _
      rw [moment_const, if_neg hs.ne_empty.symm, mul_zero]
  | succ n ih =>
    obtain ⟨α, _, _, G, hg⟩ := ih
    let c (z : ℝ) : ℝ := if z ≤ 1 then 0 else 2
    refine ⟨α ⊕ Fin (d+1), inferInstance, inferInstance,
      fun z => select d (G (2*z - c z)) (c z), ?_⟩
    intro z hz hu
    have hc : c z = 0 ∨ c z = 2 := by unfold c; split <;> simp
    have hr : 0 ≤ 2*z - c z ∧ 2*z - c z ≤ 2 := by
      unfold c
      split <;> constructor <;> linarith
    obtain ⟨hb, hl, hh, hv⟩ := hg _ hr.1 hr.2
    refine ⟨?_, ?_, ?_, select_vanish d _ _ hv⟩
    · intro y
      dsimp only
      rcases select_cases d (G (2*z-c z)) (c z) y with he | he
      · rw [he]
        exact hb _
      · rw [he]
        exact hc
    · rw [select_mean]
      linarith only [hl]
    · rw [select_mean, pow_succ, ← div_div]
      linarith only [hh]

end CoinProof
open CoinProof

/-- The construction works on the full range of absolute differences
of two signs. This lets a strengthened witness use twice its mass. -/
theorem coins_full (d N : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (F : ℝ → Cube κ → ℝ),
      ∀ z : ℝ, 0 ≤ z → z ≤ 2 →
        (∀ y, F z y = 0 ∨ F z y = 2) ∧ z ≤ avg (F z) ∧ avg (F z) ≤ z + eps N / 2 ∧
        ∀ S : Finset κ, S.Nonempty → S.card ≤ d → moment (F z) S = 0 := by
  obtain ⟨α, _, _, F, hf⟩ := build d (N+2)
  refine ⟨α, inferInstance, inferInstance, F, fun z hz hu => ?_⟩
  obtain ⟨hb, hl, hh, hv⟩ := hf z hz hu
  refine ⟨hb, hl, ?_, hv⟩
  rw [eps]
  apply hh.trans_eq
  rw [pow_add]
  ring

theorem coins : Coins := by
  intro d N
  obtain ⟨α, _, _, F, hf⟩ := coins_full d N
  exact ⟨α, inferInstance, inferInstance, F, fun z hz hu => hf z hz (by linarith)⟩

#print axioms Hierarchy.coins

end
end Hierarchy
