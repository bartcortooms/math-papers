import UTensorIdentity
import HierarchyBessel

/-! Multiply all three functions in a witness by one fresh sign. The
mass and residual bound are unchanged, and the degree increases by one. -/
namespace Hierarchy
noncomputable section
open Finset Switch
namespace TensorProof

private def fresh : Cube Unit → ℝ := chi {()}

private theorem fresh_abs (y : Cube Unit) : |fresh y| = 1 := by
  cases hy : y () <;> simp [fresh, chi, hy, bit]

private theorem fresh_sq (y : Cube Unit) : fresh y * fresh y = 1 := by
  rw [← sq, ← sq_abs, fresh_abs, one_pow]

private theorem fresh_lower (B : Finset Unit) (hb : B.card < 1) : moment fresh B = 0 := by
  have hne : ({()} : Finset Unit) ≠ B := by rintro rfl; simp at hb
  rw [fresh, orthogonal, if_neg hne]

variable {ι : Type} {d : ℕ} {p D R : Cube ι → ℝ}

private theorem fresh_aligned (h : Aligned p D) :
    Aligned (join p fresh) (join D fresh) := by
  intro z
  obtain ⟨hb, hp⟩ := h (z ∘ Sum.inl)
  constructor
  · rw [join, abs_mul, fresh_abs, mul_one]
    exact hb
  · intro hn
    rw [join, join, mul_mul_mul_comm, fresh_sq, mul_one]
    exact hp fun hz => hn (by rw [join, hz, zero_mul])

variable [Fintype ι] [DecidableEq ι]

private theorem fresh_residual (hr : Residual d D R) :
    Residual (d+1) (join D fresh) (join R fresh) := by
  constructor
  · intro S hs
    obtain ⟨A, B, rfl⟩ := split_set S
    rw [card_disjSum] at hs
    rw [moment_join]
    by_cases h : B.card < 1
    · rw [fresh_lower B h, mul_zero]
    · rw [hr.1 A (by omega), zero_mul]
  · intro S hs
    obtain ⟨A, B, rfl⟩ := split_set S
    rw [card_disjSum] at hs
    rw [moment_join, moment_join]
    by_cases h : B.card < 1
    · rw [fresh_lower B h, mul_zero, mul_zero]
    · rw [hr.2 A (by omega)]

private theorem fresh_mass (D : Cube ι → ℝ) :
    avg (fun z => |join D fresh z|) = avg (fun x => |D x|) := by
  have he : (fun z => |join D fresh z|) =
      join (fun x => |D x|) (fun _ : Cube Unit => (1:ℝ)) := by
    funext z
    simp only [join, abs_mul, fresh_abs]
  rw [he, avg_join, avg_const, mul_one]

end TensorProof
open TensorProof

theorem lift_witness : Lift := by
  intro d L N h
  obtain ⟨ι, _, _, p, D, R, hp, ha, hr, hm, hb⟩ := h
  have hs : Homogeneous 1 fresh := Homogeneous.term {()} (by simp)
  refine ⟨ι ⊕ Unit, inferInstance, inferInstance, join p fresh, join D fresh, join R fresh,
    homogeneous_join hp hs, fresh_aligned ha, fresh_residual hr, ?_, ?_⟩
  · rw [fresh_mass]
    exact hm
  · intro z
    rw [join, abs_mul, fresh_abs, mul_one]
    exact hb _

#print axioms Hierarchy.lift_witness

end
end Hierarchy
