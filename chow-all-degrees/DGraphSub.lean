import DBase
import ChowAnti

/-! On an affine hyperplane, solve for a single coordinate and substitute
into each monomial. The resulting score agrees on both ends of each edge
meeting the hyperplane. This keeps the ambient cube unchanged. -/
namespace Chow.Deg.Graph
noncomputable section
open Finset AntiProof
open scoped Classical

variable {ι : Type} [DecidableEq ι] {d : ℕ} {S : Finset ι}

lemma twice (i : ι) (x : Cube ι) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private lemma remove {i : ι} (hi : i ∈ S) (x : Cube ι) :
    chi S x = bit (x i) * chi (S.erase i) x := by
  exact (mul_prod_erase S (fun j => bit (x j)) hi).symm

private lemma fixed {i : ι} (hi : i ∉ S) (x : Cube ι) :
    chi S (toggle i x) = chi S x := by
  apply prod_congr rfl
  intro j hj
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [toggle, h]

private lemma negated {i : ι} (hi : i ∈ S) (x : Cube ι) :
    chi S (toggle i x) = -chi S x := by
  rw [remove hi, fixed (notMem_erase i S), bit_toggle, neg_mul, remove hi]

theorem toggle_poly (i : ι) {p : Cube ι → ℝ} (hp : Poly d p) :
    Poly d (fun x => p (toggle i x)) := by
  induction hp with
  | zero => exact Poly.zero
  | term S hS =>
    by_cases hi : i ∈ S
    · simpa only [negated hi, neg_one_mul] using (Poly.scale (-1) (Poly.term S hS))
    · simp only [fixed hi]
      exact Poly.term S hS
  | add _ _ h₁ h₂ => exact Poly.add h₁ h₂
  | scale c _ h => exact Poly.scale c h

private lemma times_bit (i : ι) (hS : S.card < d) :
    Poly d (fun x => bit (x i) * chi S x) := by
  by_cases hi : i ∈ S
  · have he (x : Cube ι) : bit (x i) * chi S x = chi (S.erase i) x := by
      rw [remove hi, ← mul_assoc]
      cases hb : x i <;> simp [bit, zi]
    simp only [he]
    exact Poly.term _ (le_trans card_erase_le hS.le)
  · have he (x : Cube ι) : bit (x i) * chi S x = chi (insert i S) x := by
      simp [chi, prod_insert hi]
    simp only [he]
    exact Poly.term _ (by rw [card_insert_of_notMem hi]; exact hS)

variable [Fintype ι]

omit [DecidableEq ι] in
lemma aff_lin (a : Option ι → ℝ) (x : Cube ι) :
    Q.aff a x = a none + lin (fun i => a (some i)) x := by
  simp [Q.aff, Fintype.sum_option, Q.coord, Option.elim, lin]

lemma aff_flip (a : Option ι → ℝ) (i : ι) (x : Cube ι) (hx : Q.aff a x = 0) :
    Q.aff a (toggle i x) = -2 * (a (some i) * bit (x i)) := by
  rw [aff_lin] at hx ⊢
  linarith only [hx, lin_toggle (fun j => a (some j)) i x]

private lemma times_aff (a : Option ι → ℝ) (hS : S.card < d) :
    Poly d (fun x => Q.aff a x * chi S x) := by
  simp only [aff_lin, lin, add_mul, sum_mul, mul_assoc]
  refine Poly.add (Poly.scale _ (Poly.term _ hS.le)) ?_
  suffices hs : ∀ t : Finset ι,
      Poly d (fun x => ∑ j ∈ t, a (some j) * (bit (x j) * chi S x)) from hs univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Poly.zero (d := d) (ι := ι))
  | @insert j t hj ih =>
    simp only [sum_insert hj]
    exact Poly.add (Poly.scale _ (times_bit j hS)) ih

theorem substitute (a : Option ι → ℝ) (i : ι) (hi : a (some i) ≠ 0)
    {p : Cube ι → ℝ} (hp : Poly d p) :
    ∃ q, Poly d q ∧ ∀ x, Q.aff a x = 0 → q x = p x ∧ q (toggle i x) = p x := by
  induction hp with
  | zero => exact ⟨_, Poly.zero, fun _ _ => ⟨rfl, rfl⟩⟩
  | term S hS =>
    by_cases h : i ∈ S
    · have hlt : (S.erase i).card < d := lt_of_lt_of_le (card_erase_lt_of_mem h) hS
      refine ⟨_, Poly.add (Poly.term S hS)
        (Poly.scale (-(a (some i))⁻¹) (times_aff a hlt)), ?_⟩
      intro x hx
      constructor
      · simp [hx]
      · rw [negated h, aff_flip a i x hx, fixed (notMem_erase i S), remove h]
        field_simp
        ring
    · exact ⟨_, Poly.term S hS, fun x _ => ⟨rfl, fixed h x⟩⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨q, hq, eq⟩ := h₁
    obtain ⟨r, hr, er⟩ := h₂
    refine ⟨_, Poly.add hq hr, ?_⟩
    intro x hx
    simp [(eq x hx).1, (eq x hx).2, (er x hx).1, (er x hx).2]
  | scale c _ h =>
    obtain ⟨q, hq, eq⟩ := h
    refine ⟨_, Poly.scale c hq, ?_⟩
    intro x hx
    simp [(eq x hx).1, (eq x hx).2]

end
end Chow.Deg.Graph
