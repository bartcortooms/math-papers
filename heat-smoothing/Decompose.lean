import ExpectedProduct
import Fourier

/-!
# Hoeffding projections from coordinate averages

The product extension of `heat.tex` §1, Theorem 1 (`main`), uses the Hoeffding
components `Q_S` defined at the start of `products.md` in place of Walsh components.
The coordinate formulation supplies only averages `keep S`. Recover the components
by Möbius inversion on subsets, then derive the projection laws from
`keep S ∘ keep T = keep (S ∩ T)`.
-/

namespace HeatCube.Replicas.Coordinates
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {C : Coordinates Ω n m p} {f : ArrayFn Ω n}

/-- Product component `Q_S` for the extension of §1, Theorem 1 (`main`).
Subtract the contributions of all proper subsets of `S` from the average retaining `S`. -/
def band (C : Coordinates Ω n m p) (S : Finset (Fin m)) : ArrayFn Ω n →ₗ[ℝ] ArrayFn Ω n :=
  S.strongInductionOn (p := fun _ => ArrayFn Ω n →ₗ[ℝ] ArrayFn Ω n)
    (fun S ih => C.keep S - ∑ T ∈ (S.powerset.erase S).attach, ih T.val
      (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp T.property).2,(mem_erase.mp T.property).1⟩))

/-- Induction helper for the product decomposition behind §1, Theorem 1 (`main`).
Each recursive call in `band` uses a strict subset of the current set. -/
lemma proper {S T : Finset (Fin m)} (h : T ∈ S.powerset.erase S) : T ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp h).2,(mem_erase.mp h).1⟩

/-- Recursion for the product extension of §1, Theorem 1 (`main`).
Evaluate `band` on an observation, dropping the subset witnesses used for termination. -/
lemma bandEq (C : Coordinates Ω n m p) (S : Finset (Fin m)) (f : ArrayFn Ω n) :
    C.band S f = C.keep S f - ∑ T ∈ S.powerset.erase S, C.band T f := by
  have recursion : C.band S = C.keep S - ∑ T ∈ S.powerset.erase S, C.band T := by
    conv_lhs => unfold band; rw [strongInductionOn_eq]
    rw [← sum_attach (S.powerset.erase S) C.band]
    rfl
  rw [recursion, LinearMap.sub_apply, LinearMap.sum_apply]

/-- Reconstruction for the product version of §1, Theorem 1 (`main`).
Summing over all subsets of `S` recovers the average retaining `S`, hence the
original observation for `S = univ` on `H`. -/
lemma bandSum (C : Coordinates Ω n m p) (S : Finset (Fin m)) (f : ArrayFn Ω n) :
    ∑ T ∈ S.powerset, C.band T f = C.keep S f := by
  rw [← sum_erase_add _ _ (mem_powerset_self S)]
  conv_lhs => rhs; rw [bandEq]
  exact add_sub_cancel _ _

/-- Auxiliary to the product extension of §1, Theorem 1 (`main`).
Each component belongs to any subspace containing all coordinate averages of `f`.
This transfers stability to the projections on both `P` and `H`. -/
lemma bandStable {V : Obs Ω n} (hk : ∀ S, C.keep S f ∈ V)
    (S : Finset (Fin m)) : C.band S f ∈ V := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [bandEq]
    exact V.sub_mem (hk S) (V.sum_mem fun T h => ih T (proper h))

/-- Uniqueness for the decomposition in the product version of §1, Theorem 1
(`main`). Equality of all subset sums determines every component, by cancellation
of the terms indexed by proper subsets. -/
lemma unique {V : Type*} [AddCommGroup V] {F G : Finset (Fin m) → V}
    (h : ∀ S : Finset (Fin m), ∑ T ∈ S.powerset, F T = ∑ T ∈ S.powerset, G T) (S : Finset (Fin m)) :
    F S = G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    -- After separating the top term, both proper-subset sums coincide.
    have equalTotals := h S
    rw [← sum_erase_add _ F (mem_powerset_self S), ← sum_erase_add _ G (mem_powerset_self S),
      sum_congr (s₂ := S.powerset.erase S) rfl (fun T ht => ih T (proper ht))] at equalTotals
    exact add_left_cancel equalTotals

/-- Product analogue of the level calculation for §1, (2) (`heat`).
Averaging outside `S` retains the entire `T`-component exactly when `T ⊆ S`,
and kills it otherwise. -/
lemma keepBand (hf : f ∈ C.H) (S T : Finset (Fin m)) :
    C.keep S (C.band T f) = if T ⊆ S then C.band T f else 0 := by
  refine unique (F := fun U => C.keep S (C.band U f))
    (G := fun U => if U ⊆ S then C.band U f else 0) ?_ T
  intro U
  -- On both sides the subset sum over U is the average retaining S ∩ U.
  have retainedSets : U.powerset.filter (fun T => T ⊆ S) = (S ∩ U).powerset := by
    ext; simp [subset_inter_iff,and_comm]
  rw [← map_sum, bandSum, C.fubini f hf, ← sum_filter, retainedSets, bandSum]

/-- Projection law for the product decomposition behind §1, Theorem 1 (`main`).
The `S`-component of the `T`-component vanishes for distinct indices and equals
the original component when the indices agree. -/
lemma bandBand (hf : f ∈ C.H) (S T : Finset (Fin m)) :
    C.band S (C.band T f) = if S = T then C.band T f else 0 := by
  refine unique (F := fun U => C.band U (C.band T f))
    (G := fun U => if U = T then C.band T f else 0) ?_ S
  intro U
  rw [bandSum, keepBand hf]
  simp

/-- Tail hypothesis in the product extension of §1, Theorem 1 (`main`).
If every average retaining fewer than `d` coordinates vanishes, then so does each
Hoeffding component of order below `d`. -/
lemma tailBand {d : ℕ} (ht : C.tail d f) (S : Finset (Fin m)) :
    S.card < d → C.band S f = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    rw [bandEq, ht S h, sum_eq_zero, sub_zero]
    exact fun T hT => ih T (proper hT) ((card_lt_card (proper hT)).trans h)

end
end HeatCube.Replicas.Coordinates
