import DLBase
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
The energy identity for biased restrictions. We compare the two quadratic forms
entry by entry. Summing over the Fourier supports produces a tensor product,
so the only probabilistic calculation is a three-state sum at a single site.
-/
namespace DL
noncomputable section
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The factor left at one coordinate after summing the squared coefficients. -/
private def edge (p : ℝ) (z : Bool → ℝ) (c : ℝ) (a b : Bool) : ℝ :=
  bm p a * bm p b * (1 + z a * z b * c)

/-- Squaring coefficients and summing over supports gives the product kernel. -/
private theorem as_kernel (p : α → ℝ) (z : α → Bool → ℝ) (c : α → ℝ)
    (g : Bits α → ℝ) :
    (∑ S : Finset α, (∑ x : Bits α, law p x * (g x * ∏ i ∈ S, z i (x i)))^2 *
      ∏ i ∈ S, c i) =
    ∑ x : Bits α, ∑ y : Bits α,
      (g x * g y) * ∏ i, edge (p i) (z i) (c i) (x i) (y i) := by
  simp only [sq, sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [edge, law, prod_mul_distrib, prod_one_add, powerset_univ, mul_sum]
  apply sum_congr rfl
  intro s _
  ring

private def cell (ρ p : ℝ) (a b : Bool) (r : Option Bool) (x y : Bool) : ℝ :=
  if r.getD x = a ∧ r.getD y = b then rm ρ p r * edge (1/2) sgn 2 x y else 0

/-- At each coordinate the restriction acts on the two arguments with the
same fixed value, or leaves both bits free. -/
private theorem single_site (ρ p : ℝ) (hp : 0 < p ∧ p < 1) (a b : Bool) :
    edge p (xi p) (1 + tau ρ p) a b =
    ∑ r : Option Bool, ∑ x : Bool, ∑ y : Bool, cell ρ p a b r x y := by
  have hp0 := hp.1
  have hp1 := sub_pos.mpr hp.2
  unfold edge xi tau
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (mul_pos hp0 hp1).le]
  cases a <;> cases b <;>
    simp [Fintype.sum_option, cell, edge, bm, rm, sgn, bit] <;>
    field_simp <;> ring

private theorem collapse (ρ : ℝ) (p : α → ℝ) (f : Bits α → ℝ) (r : Res α)
    (x y : Bits α) :
    (∑ a : Bits α, ∑ b : Bits α, (f a * f b) *
      ∏ i, cell ρ (p i) (a i) (b i) (r i) (x i) (y i)) =
    rlaw ρ p r * ((f (fill r x) * f (fill r y)) *
      ∏ i, edge (1/2) sgn 2 (x i) (y i)) := by
  have h (a b : Bits α) :
      (∀ i, (r i).getD (x i) = a i ∧ (r i).getD (y i) = b i) ↔
        fill r x = a ∧ fill r y = b := by
    simp only [funext_iff, fill, forall_and]
  simp only [cell, Fintype.prod_ite_zero]
  simp only [h, ite_and, mul_ite, mul_zero,
    prod_mul_distrib, rlaw]
  simp
  ring

private theorem rotate {A B C D : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (g : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, g a b c d := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  exact sum_comm

private theorem swap_blocks {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] (g : A → B → C → D → E → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g a b c d e) =
    ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, g a b c d e := by
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ e, ∑ b, g a b c d e := sum_congr rfl fun a _ => rotate (g a)
    _ = _ := rotate (fun a c d e => ∑ b, g a b c d e)

theorem energy (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (ρ : ℝ) (f : Bits α → ℝ) :
    (∑ r : Res α, rlaw ρ p r * ∑ S : Finset α, (2:ℝ)^S.card *
      (walsh (fun x => f (fill r x)) S)^2) =
    ∑ S : Finset α, (fc (law p) p f S)^2 * ∏ i ∈ S, (1+tau ρ (p i)) := by
  have fair (g : Bits α → ℝ) : (∑ S : Finset α, (2:ℝ)^S.card * (walsh g S)^2) =
      ∑ x : Bits α, ∑ y : Bits α, (g x * g y) * ∏ i, edge (1/2) sgn 2 (x i) (y i) := by
    rw [← as_kernel (fun _ => 1/2) (fun _ => sgn) (fun _ => 2) g]
    apply sum_congr rfl
    intro S _
    rw [prod_const, mul_comm]
    rfl
  simp_rw [fair]
  symm
  unfold fc char
  rw [as_kernel p (fun i => xi (p i)) (fun i => 1+tau ρ (p i)) f]
  simp_rw [fun i => single_site ρ (p i) (hp i), Fintype.prod_sum, mul_sum]
  rw [swap_blocks]
  simp_rw [collapse]

#print axioms energy

end
end DL
