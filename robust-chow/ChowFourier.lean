import ChowFourierAtoms
import ChowFourierEnergy

/-! Retain the frequencies whose characteristic function has magnitude
at least the reciprocal of the grid size. -/
namespace Chow
noncomputable section
open Finset Chow.Fourier

private theorem kept_mass {p d : ℕ} (hp : 0 < p) (f : Index p d → ℝ)
    (hf : ∀ a, f a ≤ 1) :
    (∑ a, f a) ≤ ((univ.filter (fun a => 1 / (p : ℝ)^d ≤ f a)).card : ℝ) + 1 := by
  have hp' : (0 : ℝ) < (p : ℝ)^d := by positivity
  calc
    _ ≤ ∑ a, ((if 1 / (p : ℝ)^d ≤ f a then 1 else 0) + 1 / (p : ℝ)^d) := by
      refine sum_le_sum fun a _ => ?_
      split
      · exact (hf a).trans (le_add_of_nonneg_right (by positivity))
      · rename_i h
        rw [zero_add]
        exact le_of_not_ge h
    _ = _ := by
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (Index p d) : ℝ) = (p : ℝ)^d := by simp [Index]
      rw [hcard, mul_one_div, div_self hp'.ne']

theorem grid : Grid := by
  intro ι _ _ L d B hL hd hB
  let p := modulus L
  have hp : 0 < p := by unfold p modulus; positivity
  let S := univ.filter (fun a : Index p d => 1 / (p : ℝ)^d ≤ |cf p B (vec a)|)
  refine ⟨S.image vec, ?_, ?_, ?_⟩
  · intro a ha j
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (a j).isLt⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    exact cf_energy B hL hd hB (vec u) (vec v)
      (mem_filter.mp hu).2 (mem_filter.mp hv).2 hab
  · intro y
    rw [card_image_of_injective S vec_injective]
    refine (atom hp B y).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine kept_mass hp (fun a : Index p d => |cf p B (vec a)|) fun a => ?_
    change |cf p B (vec a)| ≤ 1
    rw [cf, abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

#print axioms grid

end
end Chow
