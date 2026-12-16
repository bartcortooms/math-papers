import QStageTarget
import ChowClip
import ChowCounting
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Perm

/-! Simultaneous clipping on a rectangular box of integer rows. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Matrix

namespace TruncProof

variable {d : ℕ}

private def rows (b : Row d) : Finset (Vec d) :=
  Fintype.piFinset fun i => Icc (-⌊b i⌋) ⌊b i⌋

private theorem mem_rows (b : Row d) (y : Vec d) :
    y ∈ rows b ↔ ∀ i, |(y i : ℝ)| ≤ b i := by
  rw [rows, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

private theorem rows_span (b : Row d) (hb : ∀ i, 1 ≤ b i) : spans (rows b) := by
  intro v hv
  funext j
  let e : Vec d := fun i => if j = i then 1 else 0
  have he : e ∈ rows b := by
    rw [mem_rows]
    intro i
    exact le_trans (by unfold e; split <;> norm_num) (hb i)
  simpa [eval, e, ite_mul] using hv e he

/-- In the replaced column use K once, and in every other column use
its own bound. The factor at the replaced position is harmless since b ≥ 1. -/
private theorem numerator (M : Matrix (Fin d) (Fin d) ℝ) (b t : Row d)
    {K : ℝ} (hK : 0 < K) (hb : ∀ j, 1 ≤ b j) (hM : ∀ i j, |M i j| ≤ b j)
    (ht : ∀ i, |t i| ≤ K) (k : Fin d) :
    |M.cramer t k| ≤ (d.factorial : ℝ) * ((∏ j, b j) * K) := by
  rw [Matrix.cramer_apply, Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (∏ j, b j) * K := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
      calc
        _ ≤ ∏ j : Fin d, b j * (if j = k then K else 1) := by
          refine prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
          by_cases h : j = k
          · subst j
            rw [Matrix.updateCol_self, if_pos rfl]
            exact (ht _).trans (le_mul_of_one_le_left hK.le (hb k))
          · rw [Matrix.updateCol_ne h, if_neg h, mul_one]
            exact hM _ _
        _ = _ := by rw [prod_mul_distrib]; simp
    _ = _ := by simp [Fintype.card_perm]

private theorem coefficient (A : Matrix (Fin d) (Fin d) ℤ) (b u : Row d)
    {K : ℝ} (hK : 0 < K) (hb : ∀ j, 1 ≤ b j) (hA : ∀ i, A i ∈ rows b)
    (hu : ∀ i, |eval (A i) u| ≤ K) (hd : detR A ≠ 0) (k : Fin d) :
    |u k| ≤ K * ((d:ℝ)+1)^d * ∏ j, b j := by
  let M := A.map (fun x => (x:ℝ))
  have hM : ∀ i j, |M i j| ≤ b j := fun i => (mem_rows b (A i)).mp (hA i)
  have hdet : 1 ≤ |M.det| := by
    have hn : A.det ≠ 0 := by simpa [detR] using hd
    have hpos : (1:ℤ) ≤ |A.det| := by have := abs_pos.mpr hn; omega
    unfold M
    rw [← Int.cast_det]
    exact_mod_cast hpos
  have hnum := numerator M b (M *ᵥ u) hK hb hM hu k
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul] at hnum
  have hf : (d.factorial:ℝ) ≤ ((d:ℝ)+1)^d := by
    calc
      _ ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have hprod : 0 ≤ ∏ j, b j := prod_nonneg fun j _ => zero_le_one.trans (hb j)
  calc
    _ ≤ |M.det| * |u k| := le_mul_of_one_le_left (abs_nonneg _) hdet
    _ ≤ (d.factorial : ℝ) * ((∏ j, b j) * K) := hnum
    _ ≤ ((d:ℝ)+1)^d * ((∏ j, b j) * K) :=
      mul_le_mul_of_nonneg_right hf (mul_nonneg hprod hK.le)
    _ = _ := by ring

end TruncProof

open TruncProof in
theorem truncate : Truncate := by
  intro θ _ _ V b K hK hb
  let d := Fintype.card θ
  let e : Fin d ≃ θ := (Fintype.equivFin θ).symm
  let B : Row d := fun j => b (e j)
  have hB (j : Fin d) : 1 ≤ B j := hb (e j)
  obtain ⟨u, T, hspan, hsub, _, hu, hclip⟩ :=
    clip d (rows B) (fun j => V (e j)) K (rows_span B hB) hK
  obtain ⟨A, ha, hdet, _⟩ := counting d T hspan
  let U (i : θ) := u (e.symm i)
  refine ⟨U, ?_, ?_⟩
  · intro j
    have h := coefficient A B u hK hB (fun i => hsub (ha i))
      (fun i => hu _ (ha i)) hdet (e.symm j)
    rw [show (∏ i, B i) = ∏ i, b i from e.prod_comp b] at h
    exact h
  · intro z hz
    let y : Vec d := fun j => z (e j)
    have hy : y ∈ rows B := (mem_rows B y).mpr fun j => hz (e j)
    have hv : eval y (fun j => V (e j)) = ∑ i, (z i : ℝ) * V i :=
      e.sum_comp (fun i => (z i:ℝ) * V i)
    have he : eval y u = ∑ i, (z i : ℝ) * U i := by
      simpa only [eval, y, U, Equiv.symm_apply_apply] using
        e.sum_comp (fun i => (z i:ℝ) * U i)
    have h := hclip y hy
    rw [hv, he] at h
    exact h

#print axioms truncate

end
end Chow.Q
