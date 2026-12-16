import DRowsTarget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The row span described by vanishing linear forms. One new point
outside the span gives one additional independent row. -/
namespace Chow.Deg.RowsProof
noncomputable section
open Finset

variable {ι : Type} {F : Finset (Finset ι)} {S : Finset (Cube ι)} {x : Cube ι}

def hull (F : Finset (Finset ι)) (S : Finset (Cube ι)) (x : Cube ι) : Prop :=
  ∀ a : ↥F → ℝ, (∀ z ∈ S, form F a z = 0) → form F a x = 0

theorem count (hS : freeRows F S) : S.card ≤ F.card := by
  have hi : LinearIndependent ℝ (fun x : S => fun j : F => chi j x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf x
    obtain ⟨a, ha, hz⟩ := hS x x.property
    have ht : ∑ z : S, f z * form F a z = 0 := by
      simp only [form, mul_sum, mul_left_comm (f _) (a _)]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      have h := congrFun hf j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [← mul_sum, h, mul_zero]
    rw [sum_eq_single x] at ht
    · exact (mul_eq_zero.mp ht).resolve_right ha
    · intro z _ hne
      rw [hz z z.property (fun e => hne (Subtype.ext e)), mul_zero]
    · simp
  simpa only [Fintype.card_coe, Module.finrank_pi] using hi.fintype_card_le_finrank

theorem outside (h : ¬hull F S x) : x ∉ S := fun hx => h (fun _ ha => ha _ hx)

theorem extend [DecidableEq (Cube ι)] (hS : freeRows F S) (hx : ¬hull F S x) :
    freeRows F (insert x S) := by
  unfold hull at hx
  push_neg at hx
  obtain ⟨b, hb, hbx⟩ := hx
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨b, hbx, fun z hz hn => hb z ((mem_insert.mp hz).resolve_left hn)⟩
  obtain ⟨a, hay, ha⟩ := hS y hy
  let c := fun j => form F b x * a j - form F a x * b j
  have he (z : Cube ι) : form F c z = form F b x * form F a z - form F a x * form F b z := by
    simp only [form, c, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  refine ⟨c, ?_, ?_⟩
  · rw [he, hb y hy, mul_zero, sub_zero]
    exact mul_ne_zero hbx hay
  · intro z hz hne
    rw [he]
    rcases mem_insert.mp hz with rfl | hz
    · ring
    · rw [ha z hz hne, hb z hz, mul_zero, mul_zero, sub_zero]

theorem interpolate (a : ↥S → ↥F → ℝ) (hd : ∀ i, form F (a i) i ≠ 0)
    (hz : ∀ i z : S, z ≠ i → form F (a i) z = 0)
    (hx : hull F S x) (M : Finset ι) (hM : M ∈ F) :
    chi M x = ∑ i : S, (form F (a i) x / form F (a i) i) * chi M i := by
  classical
  let m : F := ⟨M, hM⟩
  let c (j : F) := (if j = m then (1:ℝ) else 0) -
    ∑ i : S, (a i j / form F (a i) i) * chi M i
  have he (z : Cube ι) : form F c z = chi M z -
      ∑ i : S, (form F (a i) z / form F (a i) i) * chi M i := by
    have hu : (∑ j : F, (if j = m then (1:ℝ) else 0) * chi j z) = chi M z := by
      simp [m]
    rw [form]
    simp only [c, sub_mul, sum_sub_distrib, hu]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [form, form, sum_div, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hc : ∀ z ∈ S, form F c z = 0 := by
    intro z h
    let k : S := ⟨z,h⟩
    rw [he, sum_eq_single k]
    · change chi M k - (form F (a k) k / form F (a k) k) * chi M k = 0
      rw [div_self (hd k), one_mul, sub_self]
    · intro i _ hi
      change (form F (a i) k / form F (a i) i) * chi M i = 0
      rw [hz i k (Ne.symm hi), zero_div, zero_mul]
    · simp
  exact sub_eq_zero.mp ((he x).symm.trans (hx c hc))

end
end Chow.Deg.RowsProof
