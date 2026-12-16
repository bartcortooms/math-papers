import QSplitEnergy

/-! Separate head, mixed and tail terms of the quadratic score. A
constant coordinate on the head also accounts for the linear terms. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace SplitProof

variable {ι κ θ : Type}

private def headCoef (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) : Option ι × Option ι → ℝ
  | (none, none) => c
  | (some i, none) => b i
  | (none, some _) => 0
  | (some i, some j) => A i j / 2

private def slope (b : κ → ℝ) (C : κ → ι → ℝ) (j : κ) : Option ι → ℝ
  | none => b j
  | some i => C j i

variable [Fintype ι] [Fintype κ]

private theorem head_eval (c : ℝ) (b : ι → ℝ) (A : ι → ι → ℝ) (x : Cube ι) :
    headPart (headCoef c b A) x = score c b A x := by
  simp [headPart, Fintype.sum_prod_type, Fintype.sum_option, headCoef, coord, Option.elim,
    score, lin, quad, sum_add_distrib, div_mul_eq_mul_div, ← sum_div, mul_assoc, add_assoc]

private theorem slope_eval (b : κ → ℝ) (C : κ → ι → ℝ) (x : Cube ι) (y : Cube κ) :
    lin (fun j => aff (slope b C j) x) y =
      lin b y + ∑ j, ∑ i, C j i * bit (x i) * bit (y j) := by
  simp [lin, aff, Fintype.sum_option, slope, coord, Option.elim, add_mul, sum_mul,
    sum_add_distrib]

variable [Fintype θ]

private theorem split_sum (e : ι ⊕ κ ≃ θ) (f : θ → ℝ) :
    ∑ i, f i = (∑ i, f (e (.inl i))) + ∑ j, f (e (.inr j)) := by
  rw [← e.sum_comp f, Fintype.sum_sum_type]

private theorem split_lin (e : ι ⊕ κ ≃ θ) (v : θ → ℝ) (x : Cube ι) (y : Cube κ) :
    lin v (placed e x y) = lin (fun i => v (e (.inl i))) x +
      lin (fun j => v (e (.inr j))) y := by
  simp [lin, split_sum e, placed]

private theorem split_quad (e : ι ⊕ κ ≃ θ) (M : θ → θ → ℝ) (hM : valid M)
    (x : Cube ι) (y : Cube κ) :
    quad M (placed e x y) =
      quad (fun i j => M (e (.inl i)) (e (.inl j))) x +
      (∑ j, ∑ i, M (e (.inr j)) (e (.inl i)) * bit (x i) * bit (y j)) +
      quad (fun i j => M (e (.inr i)) (e (.inr j))) y := by
  have hcross : (∑ i, ∑ j, M (e (.inl i)) (e (.inr j)) * bit (x i) * bit (y j)) =
      ∑ j, ∑ i, M (e (.inr j)) (e (.inl i)) * bit (x i) * bit (y j) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hM.2]
  have hswap : (∑ j, ∑ i, M (e (.inr j)) (e (.inl i)) * bit (y j) * bit (x i)) =
      ∑ j, ∑ i, M (e (.inr j)) (e (.inl i)) * bit (x i) * bit (y j) := by
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [quad, split_sum e, placed, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, sum_add_distrib, hcross, hswap]
  ring

theorem expand_score (e : ι ⊕ κ ≃ θ) (c : ℝ) (v : θ → ℝ) (M : θ → θ → ℝ)
    (hM : valid M) :
    ∃ (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ),
      ∀ x y, score c v M (placed e x y) =
        model u a (quad (fun i j => M (e (.inr i)) (e (.inr j)))) x y := by
  refine ⟨headCoef c (fun i => v (e (.inl i))) (fun i j => M (e (.inl i)) (e (.inl j))),
    slope (fun j => v (e (.inr j))) (fun j i => M (e (.inr j)) (e (.inl i))), ?_⟩
  intro x y
  rw [model, head_eval, slope_eval, score, score, split_lin, split_quad e M hM]
  ring

end SplitProof
open SplitProof

theorem split_score : Split := by
  intro θ _ _ L c v M H _ hM hcard htail
  let e := Equiv.sumCompl (fun i => i ∈ H)
  let A (i j : {i // i ∉ H}) := M i j
  obtain ⟨u, a, he⟩ := expand_score e c v M hM
  refine ⟨{i // i ∈ H}, {i // i ∉ H}, inferInstance, inferInstance, inferInstance,
    inferInstance, e, u, a, quad A, ?_, ⟨poly_quad A, ?_⟩, he⟩
  · simpa using hcard
  · have hA : valid A := ⟨fun i => hM.1 i, fun i j => hM.2 i j⟩
    have hc : ∀ i, i ∈ Hᶜ ↔ i ∉ H := fun _ => mem_compl
    simp only [sum_subtype Hᶜ hc] at htail
    rw [quad_energy A hA]
    have hp : (2 : ℝ)^(800*L) ≤ 2^(1000*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold A
    linarith only [htail, hp, show 0 ≤ (2 : ℝ)^(800*L) by positivity]

#print axioms Chow.Q.split_score

end
end Chow.Q
