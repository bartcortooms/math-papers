import QPackParity
import Mathlib.Algebra.BigOperators.Fin

/-! Differences of the halved set span a subspace of the old direction
space. Extend generators one row at a time, charging for the rank gained. -/
namespace Chow.Q.PackProof
noncomputable section
open Finset
open scoped Classical

variable {d s : ℕ}

def directions (G : Finset (Vec d)) : Submodule ℝ (Row d) :=
  Submodule.span ℝ {v | ∃ x ∈ G, ∃ y ∈ G, realVec (x-y) = v}

theorem diff_mem {G : Finset (Vec d)} (x : Vec d) (hx : x ∈ G) (y : Vec d)
    (hy : y ∈ G) : realVec (x-y) ∈ directions G :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem directions_le {G : Finset (Vec d)} {U : Submodule ℝ (Row d)}
    (h : ∀ x ∈ G, ∀ y ∈ G, realVec (x-y) ∈ U) : directions G ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

def generates (k : Fin s → Vec d) (U : Submodule ℝ (Row d)) : Prop :=
  ∀ v ∈ U, ∃ t : Fin s → ℝ, v = ∑ j, t j • realVec (k j)

private theorem generate_insert {k : Fin s → Vec d} {U : Submodule ℝ (Row d)}
    (x : Vec d) (hk : generates k U) :
    generates (Fin.cons x k : Fin (s+1) → Vec d)
      (Submodule.span ℝ (insert (realVec x) (U : Set (Row d)))) := by
  intro v hv
  rw [Submodule.mem_span_insert, Submodule.span_eq] at hv
  obtain ⟨a, y, hy, rfl⟩ := hv
  obtain ⟨t, ht⟩ := hk y hy
  refine ⟨Fin.cons a t, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ht]

variable {ι : Type} [Fintype ι]

def cost (B : Matrix ι (Fin d) ℤ) (k : Fin s → Vec d) : ℝ :=
  ∏ j, vecSize (intLift B (k j))

theorem cost_nonneg (B : Matrix ι (Fin d) ℤ) (k : Fin s → Vec d) : 0 ≤ cost B k :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)

private theorem size_le (B : Matrix ι (Fin d) ℤ) (x : Vec d) (R : ℝ) (hr : 1 ≤ R)
    (hx : sqLift B x ≤ R^2) : vecSize (intLift B x) ≤ (2*R)^2 := by
  have hcast (i : ι) : (intLift B x i : ℝ) = liftW B (realVec x) i := by
    simp [intLift, Matrix.mulVec, dotProduct, realVec, liftW]
  have hsum : (∑ i, |(intLift B x i : ℝ)|) ≤ sqLift B x := by
    refine sum_le_sum fun i _ => ?_
    rw [← hcast, ← sq_abs]
    exact_mod_cast Int.le_self_sq |intLift B x i|
  unfold vecSize
  nlinarith only [hsum, hx, hr, sq_nonneg (R-1)]

private theorem extend_aux (G : Finset (Vec d)) (B : Matrix ι (Fin d) ℤ)
    (W : ℝ) (hW : 1 ≤ W)
    (hs : ∀ x ∈ G, ∀ y ∈ G, vecSize (intLift B (x-y)) ≤ W)
    (n : ℕ) (U : Submodule ℝ (Row d)) (hu : U ≤ directions G)
    (hn : Module.finrank ℝ (directions G) ≤ Module.finrank ℝ U + n)
    (k : Fin s → Vec d) (hk : generates k U) (hc : s ≤ Module.finrank ℝ U) :
    ∃ (t : ℕ) (l : Fin t → Vec d), t ≤ Module.finrank ℝ (directions G) ∧
      generates l (directions G) ∧ cost B l ≤ cost B k * W^n := by
  induction n generalizing U s with
  | zero =>
    have he := Submodule.eq_of_le_of_finrank_le hu (by simpa using hn)
    exact ⟨s, k, he ▸ hc, he ▸ hk, by simp⟩
  | succ n ih =>
    by_cases h : directions G ≤ U
    · have he := le_antisymm hu h
      exact ⟨s, k, he ▸ hc, he ▸ hk, le_mul_of_one_le_right
        (cost_nonneg _ _) (one_le_pow₀ hW)⟩
    have hmiss : ∃ x ∈ G, ∃ y ∈ G, realVec (x-y) ∉ U := by
      by_contra! hcon
      exact h (directions_le hcon)
    obtain ⟨x, hx, y, hy, hxy⟩ := hmiss
    let V := Submodule.span ℝ (insert (realVec (x-y)) (U : Set (Row d)))
    have hv : V ≤ directions G :=
      Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨diff_mem x hx y hy, hu⟩)
    have hlt : U < V := by
      refine lt_of_le_not_ge (fun _ hz => Submodule.subset_span (Set.mem_insert_of_mem _ hz)) ?_
      exact fun he => hxy (he (Submodule.subset_span (Set.mem_insert _ _)))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨t, l, ht, hl, hprod⟩ := ih V hv (by omega)
      (Fin.cons (x-y) k) (generate_insert _ hk) (by omega)
    refine ⟨t, l, ht, hl, hprod.trans ?_⟩
    have he : cost B (Fin.cons (x-y) k : Fin (s+1) → Vec d) =
        vecSize (intLift B (x-y)) * cost B k := by
      unfold cost
      rw [Fin.prod_univ_succ]
      simp
    rw [he, pow_succ', ← mul_assoc, mul_comm _ W]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hs x hx y hy) (cost_nonneg _ _))
      (pow_nonneg (zero_le_one.trans hW) n)

theorem extend (G : Finset (Vec d)) (B : Matrix ι (Fin d) ℤ) (R : ℝ) (hr : 1 ≤ R)
    (h : ∀ x ∈ G, ∀ y ∈ G, sqLift B (x-y) ≤ R^2)
    (U : Submodule ℝ (Row d)) (hu : U ≤ directions G)
    (k : Fin s → Vec d) (hk : generates k U) (hc : s ≤ Module.finrank ℝ U) :
    ∃ (t : ℕ) (l : Fin t → Vec d), t ≤ Module.finrank ℝ (directions G) ∧
      generates l (directions G) ∧ cost B l ≤
      cost B k * ((2*R)^2)^(Module.finrank ℝ (directions G) - Module.finrank ℝ U) :=
  extend_aux G B _ (one_le_pow₀ (by linarith : 1 ≤ 2*R))
    (fun x hx y hy => size_le B _ R hr (h x hx y hy)) _ U hu (by omega) k hk hc

end
end Chow.Q.PackProof
