import Slots

/-!
# Covariance under resampling a selector

For the product extension of `heat.tex` §2, (5) (`gen`), compare the selections
`mix U x y` and `mix U x z` on a Hoeffding component supported on `S`. They share
the unmarked bits. On each marked block in `S`, the sample average vanishes unless
both bits agree. A resampled block contributes 1/4 to the pairing, giving
the substitution `z ↦ 1/4 + 3*z/4` of `products.md` §1.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- The two cases for sample centering in the extension of §2, (5) (`gen`).
The dual test uses the exponents `p, q`, and the energy comparison uses `2, 2`. -/
def valid (A : Independent Ω n m p) (f g : ArrayFn Ω n) :=
  (f ∈ A.P ∧ g ∈ A.Q) ∨ (f ∈ A.H ∧ g ∈ A.H)

/-- Auxiliary to the product form of §2, (5) (`gen`). The first observation lies
in `H` in either case, so its projected component depends only on the indicated slots. -/
lemma valid.left (h : valid A f g) : f ∈ A.H := h.elim (fun h => A.incl h.1) And.left

/-- Fixed-selector step for the product version of §2, (5) (`gen`).
Averaging the first selection on the marked blocks `T` contributes the probability
`(1/4)^|S ∩ T|` of matching the second selection on all relevant marked slots. -/
lemma slotMean (h : valid A f g) (S T : Finset (Fin m)) (x z : Point n) :
    mean (fun y => A.law.avg (fun a =>
        A.proj S f a (mix (markSet A.block T) x y) * g a (mix (markSet A.block T) x z))) =
      (1/4:ℝ)^(S ∩ T).card * A.law.avg (fun a =>
        A.proj S f a (mix (markSet A.block T) x z) * g a (mix (markSet A.block T) x z)) := by
  let R := markSet A.block (S ∩ T)
  have matchProbability : (1/4:ℝ)^(S ∩ T).card = (1/2:ℝ)^R.card := by
    unfold R; rw [markCard, pow_mul]; norm_num
  rw [matchProbability, ← agree R z, ← mean_mul_right]
  congr 1; funext y
  by_cases bitsAgree : ∀ i ∈ R, y i = z i
  · -- On agreement the two evaluations of the projected component coincide.
    rw [prod_eq_one (fun i hi => if_pos (bitsAgree i hi)), one_mul]
    congr 1; funext a
    rw [A.depends f h.left S a _ (mix (markSet A.block T) x z)]
    intro i hi
    by_cases ht : i ∈ markSet A.block T
    · have hR : i ∈ R := mem_filter.mpr ⟨mem_univ _, mem_inter.mpr ⟨hi,(mem_filter.mp ht).2⟩⟩
      simp [mix,ht,bitsAgree i hR]
    · simp [mix,ht]
  · -- One mismatched bit supplies a fresh sample, so centering applies.
    push Not at bitsAgree
    obtain ⟨i,hi,mismatch⟩ := bitsAgree
    obtain ⟨hs,ht⟩ := mem_inter.mp (mem_filter.mp hi).2
    have hi' : i ∈ markSet A.block T := mem_filter.mpr ⟨mem_univ _,ht⟩
    rw [prod_eq_zero hi (if_neg mismatch), zero_mul]
    exact A.center f g h S _ _ i hs (by simpa [mix,hi'])

/-- Restriction identity for the extension of §2, Lemma 2 (`erasure`).
Averaging the two restricted means over samples and frozen bits leaves the full
pairing times the coincidence probability for the fixed set of marks `T`. -/
lemma slotRest (h : valid A f g) (S T : Finset (Fin m)) :
    A.law.avg (fun a => restPair (markSet A.block T) (A.proj S f a) (g a)) =
      (1/4:ℝ)^(S ∩ T).card * dot A.law (A.proj S f) g := by
  let U := markSet A.block T
  have independentSelections : ∀ a, restPair U (A.proj S f a) (g a) =
      mean (fun x => mean fun z => mean fun y =>
        A.proj S f a (mix U x y) * g a (mix U x z)) := by
    intro a; simp only [restPair, mean_mul_right, mean_mul_left]; rfl
  change A.law.avg (fun a => restPair U _ _) = _
  simp_rw [independentSelections, interchange]
  unfold U
  simp_rw [slotMean h S T, mean_mul_left]
  rw [mean_mix (markSet A.block T) (fun x => A.law.avg (fun a => A.proj S f a x * g a x)),
    dot, interchange]

/-- One-component version of §2, (5) (`gen`) on products.
Summing over marks sends the selector parameter `z` to `1/4 + 3*z/4` on each block
of `S`. The finite sum identity holds for all real `z`. -/
lemma singlePair (h : valid A f g) (S : Finset (Fin m)) (z : ℝ) :
    levelPair A.law A.block (A.proj S f) g z = dot A.law (A.proj S f) g * (1/4 + 3/4*z)^S.card := by
  let δ := 1-z
  have hz : z = 1-δ := by dsimp [δ]; ring
  have effectiveParameter : 1 - δ + δ * (1/4) = 1/4+3/4*z := by unfold δ; ring
  unfold levelPair
  conv_lhs => rw [hz]
  simp_rw [← restId, avSum, avMul A.law (wδ δ _), slotRest h S]
  simp only [← mul_assoc]
  rw [← sum_mul, sum_w_pow, mul_comm, effectiveParameter]

/-- Orthogonality used in the product analogue of §4's proof of (3) (`energy`).
When `S` contains a block outside `T`, flipping one of its bits preserves the
`T`-component and forces the sample pairing with the `S`-component to vanish. -/
lemma slotOrth (hf : f ∈ A.H) {S T : Finset (Fin m)} (h : ¬ S ⊆ T) :
    dot A.law (A.proj S f) (A.proj T f) = 0 := by
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  obtain ⟨i,rfl⟩ := markOnto A j
  rw [dot, interchange]
  have centeredPair : ∀ x, A.law.avg (fun a => A.proj S f a x * A.proj T f a x) = 0 := by
    intro x
    have secondFixed : ∀ a, A.proj T f a (flip i x) = A.proj T f a x := by
      intro a
      apply A.depends f hf
      intro k hk; have hki : k ≠ i := fun e => hj' (e ▸ hk)
      simp [flip,hki]
    have freshPair := A.center f (A.proj T f) (.inr ⟨hf,A.stable f hf T⟩) S x (flip i x) i hj
      (by simp [flip])
    simpa only [secondFixed] using freshPair
  simp_rw [centeredPair, mean_const]

end
end HeatCube.Replicas
