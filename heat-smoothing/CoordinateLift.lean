import Decompose
import Weights

/-!
# From coordinate averages to the spectral generator and heat flow

For the product extension of `heat.tex` §1, Theorem 1 (`main`), `Coordinates` describes
resampling by averages, while `Independent` uses the projections of `products.md`.
First show that a fresh sample centers each component involving its coordinate.
Then compute the generator and heat multipliers on those components.
-/

namespace HeatCube.Replicas.Coordinates
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {C : Coordinates Ω n m p} {f : ArrayFn Ω n}

/-- Construct the projection data for the product extension of §1, Theorem 1
(`main`). A component on `S` uses only its selected slots. A fresh sample in any
block of `S` lets us average out that block, making its pairing vanish. -/
def lift (C : Coordinates Ω n m p) : Independent Ω n m p where
  law := C.law
  block := C.block
  two := C.two
  P := C.P
  H := C.H
  Q := C.Q
  incl := C.incl
  proj := C.band
  stable := fun _ h => bandStable (C.stable _ h)
  stableP := fun _ h => bandStable (C.stableP _ h)
  decompose := fun _ h => by simpa using (C.bandSum univ _).trans (C.full _ h)
  project := fun _ h => bandBand h
  half := C.half
  dual := C.dual
  pq := C.pq
  hh := C.hh
  depends := by
    intro f hf S a x y h
    -- Keeping S fixes its own component, which gives the required locality.
    have localAverage := C.depends _ (bandStable (C.stable _ hf) S) S a x y h
    simpa only [keepBand hf, if_pos (Subset.refl S)] using localAverage
  center := by
    intro f g h S x y i hi hxy
    have inH : f ∈ C.H := h.elim (fun h => C.incl h.1) And.left
    have admissiblePair : (C.band S f ∈ C.P ∧ g ∈ C.Q) ∨ (C.band S f ∈ C.H ∧ g ∈ C.H) :=
      h.imp (fun h => ⟨bandStable (C.stableP _ h.1) S, h.2⟩)
        (fun h => ⟨bandStable (C.stable _ h.1) S,h.2⟩)
    -- Averaging out the mismatched slot removes a block required by S.
    have missingBlock : ¬ S ⊆ univ.erase (C.block i) := by simp [Finset.subset_erase, hi]
    rw [C.fresh _ _ admissiblePair x y i hxy, keepBand inH, if_neg missingBlock]
    simp only [Pi.zero_apply,zero_mul]
    exact map_zero C.law.avg

/-- Expansion for the product version of §1, (2) (`heat`).
Writing the sum over all components with a containment indicator lets us
interchange the sum over components and the sum over retained sets. -/
lemma sumKeep (C : Coordinates Ω n m p) (S : Finset (Fin m)) (f : ArrayFn Ω n) :
    C.keep S f = ∑ T, if T ⊆ S then C.band T f else 0 := by
  rw [← sum_filter, ← bandSum]
  congr 1; ext; simp

/-- Generator in the product form of §1, (1) (`pair`).
The difference from averaging out coordinate `i` keeps exactly the components
containing `i`, so summing the differences gives the multiplier `S.card`. -/
lemma genEq (hf : f ∈ C.H) : C.gen f = C.lift.gen f := by
  have coordinateDifference : ∀ i, f - C.keep (univ.erase i) f =
      ∑ S, if i ∈ S then C.band S f else 0 := by
    intro i
    rw [sumKeep]
    conv_lhs => lhs; rw [← C.lift.decompose f hf]
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro S _
    change C.band S f - _ = _
    by_cases h : i ∈ S <;> simp [Finset.subset_erase,h]
  unfold gen
  -- Count each component once for every coordinate that it contains.
  simp_rw [coordinateDifference]
  rw [sum_comm]
  apply sum_congr rfl; intro S _
  rw [← sum_filter]
  have contributingIndices : (univ.filter (fun i => i ∈ S)) = S := by ext; simp
  rw [contributingIndices, sum_const, Nat.cast_smul_eq_nsmul]; rfl

/-- Retention identity for the product version of §1, (2) (`heat`).
For `0 ≤ r ≤ 1` the probability of retaining every coordinate of `T` is
`r^T.card`. The polynomial identity holds for all real `r`. -/
lemma survive (r : ℝ) (T : Finset (Fin m)) :
    ∑ S : Finset (Fin m), (if T ⊆ S then wδ r S else 0) = r^T.card := by
  -- Switch to erased sets. At zero, the generating function counts empty intersections.
  let e : Finset (Fin m) ≃ Finset (Fin m) := ⟨compl,compl,compl_compl,compl_compl⟩
  rw [← Equiv.sum_comp e (fun S => if T ⊆ S then wδ r S else 0)]
  have noErasure := sum_w_pow (1-r) 0 T
  rw [mul_zero,add_zero,sub_sub_cancel] at noErasure
  refine Eq.trans ?_ noErasure
  apply sum_congr rfl; intro S _
  change (if T ⊆ Sᶜ then wδ r Sᶜ else 0) = _
  have untouched : T ⊆ Sᶜ ↔ T ∩ S = ∅ := by
    rw [← disjoint_iff_inter_eq_empty,disjoint_left]
    exact ⟨fun h i hi => mem_compl.mp (h hi),fun h i hi => mem_compl.mpr (h hi)⟩
  simp only [untouched]
  split_ifs with h
  · simp [wδ,h,mul_comm]
  · simp [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))]

/-- Heat operator in the product form of §1, (2) (`heat`).
Averaging over the sets retained at rate `exp (-t)` weights the `T`-component by
`exp (-t * T.card)`, the spectral multiplier in `products.md`. -/
lemma flowEq (C : Coordinates Ω n m p) (t : ℝ) (f : ArrayFn Ω n) :
    C.flow t f = C.lift.flow t f := by
  change (∑ S, wδ (Real.exp (-t)) S • C.keep S f) = _
  simp_rw [sumKeep,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro T _
  have weightedComponent : ∀ S : Finset (Fin m),
      wδ (Real.exp (-t)) S • (if T ⊆ S then C.band T f else 0) =
      (if T ⊆ S then wδ (Real.exp (-t)) S else 0) • C.band T f := by
    intro S; split_ifs <;> simp
  simp_rw [weightedComponent, ← Finset.sum_smul, survive]
  rw [mul_comm (-t), Real.exp_nat_mul]; rfl

end
end HeatCube.Replicas.Coordinates
