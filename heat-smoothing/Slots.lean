import ReplicaGap

/-!
# Two bits per selector

The product extension in `products.md` §1 encodes each choice of one of four samples by
two signs. The erasure argument of `heat.tex` §2, Lemma 2 (`erasure`), counts signs in a
Walsh support. Here we also count the product coordinates touched by that support.
The distinction gives the fourth-moment cost per marked coordinate and lets us test
the degree of a lifted Hoeffding component.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- In the product extension of §2, Lemma 2 (`erasure`), marking `S` exposes exactly
two bits per coordinate. This also converts bit agreement to slot agreement in `slotMean`. -/
lemma markCard (A : Independent Ω n m p) (S : Finset (Fin m)) :
    (markSet A.block S).card = 2*S.card := by
  induction S using Finset.induction_on with
  | empty => simp [markSet]
  | insert i S hi ih =>
    let U := univ.filter (fun j => A.block j = i)
    -- The new pair of bits is disjoint from all previously marked pairs.
    have insertMarks : markSet A.block (insert i S) = U ∪ markSet A.block S := by
      ext; simp [U, markSet]
    have freshPair : Disjoint U (markSet A.block S) := by
      rw [disjoint_left]
      simp only [U, markSet, mem_filter]
      rintro j ⟨_,hj⟩ ⟨_,hj'⟩
      exact hi (hj ▸ hj')
    have pairSize : U.card = 2 := A.two i
    rw [insertMarks, card_union_of_disjoint freshPair, ih, card_insert_of_notMem hi, pairSize]
    omega

/-- For the product version of §2, (4) (`bonami`), a Walsh support uses at most two
bits per block it meets. Thus the weight 3 per bit costs at most 9 per such block. -/
lemma markSize (A : Independent Ω n m p) (S : Finset (Fin n)) :
    S.card ≤ 2*(S.image A.block).card := by
  rw [← markCard]
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, mem_image_of_mem _ hi⟩

/-- Auxiliary to product orthogonality in §4's proof of (3) (`energy`).
Every block has a selector bit that can be flipped to invoke centering in `slotOrth`. -/
lemma markOnto (A : Independent Ω n m p) (j : Fin m) : ∃ i, A.block i = j := by
  have h := A.two j
  obtain ⟨i,hi⟩ := card_pos.mp (h.symm ▸ (by decide : 0 < 2) :
    0 < (univ.filter (fun i => A.block i = j)).card)
  exact ⟨i,(mem_filter.mp hi).2⟩

/-- Auxiliary to the product form of §2, (5) (`gen`). The finite selector mean
commutes with sample expectation by linearity, so we may fix the selectors first. -/
lemma interchange (L : Law Ω) (F : Ω → Point n → ℝ) :
    L.avg (fun a => mean (F a)) = mean (fun x => L.avg (fun a => F a x)) := by
  simp only [mean, div_eq_mul_inv, avRight, avSum]

/-- Coincidence calculation for the product form of §2, (5) (`gen`).
A fresh uniform selector agrees with fixed bits on `R` with probability `(1/2)^R.card`. -/
lemma agree (R : Finset (Fin n)) (x : Point n) :
    mean (fun y => ∏ i ∈ R, if y i = x i then (1:ℝ) else 0) = (1/2:ℝ)^R.card := by
  let G := fun i b => if i ∈ R then (if b = x i then (1:ℝ) else 0) else 1
  have padWithOnes : ∀ y : Point n,
      (∏ i ∈ R, if y i = x i then (1:ℝ) else 0) = ∏ i, G i (y i) := by
    intro y; simp [G, prod_ite_mem]
  simp_rw [padWithOnes]
  rw [mean_prod G]
  have bitProbability : ∀ i, (G i true + G i false)/2 = if i ∈ R then (1:ℝ)/2 else 1 := by
    intro i; unfold G; by_cases h : i ∈ R <;> cases x i <;> norm_num [h]
  simp_rw [bitProbability]
  simp [prod_ite_mem]

/-- Degree step for the product extension of §2, Lemma 2 (`erasure`).
For fixed samples, a component on `S` has no Walsh coefficient touching more than
`S.card` blocks. See `products.md` §1, before (1)'s fourth-moment estimate. -/
lemma localCoeff (hf : f ∈ A.H) (S : Finset (Fin m)) (a : Ω) (U : Finset (Fin n))
    (hU : S.card < (U.image A.block).card) : coeff (A.proj S f a) U = 0 := by
  -- Choose a bit used by the character but outside the component's blocks.
  have outside : ¬ U.image A.block ⊆ S := fun h => (not_le.mpr hU) (card_le_card h)
  obtain ⟨j,hj,hj'⟩ := not_subset.mp outside
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have componentFixed : ∀ x, A.proj S f a (flip i x) = A.proj S f a x := by
    intro x; apply A.depends f hf S a
    intro k hk; have hki : k ≠ i := fun e => hj' (e ▸ hk)
    simp [flip,hki]
  have characterNegated : ∀ x, walsh U (flip i x) = - walsh U x := by
    intro x
    conv => lhs; arg 1; rw [← insert_erase hi]
    conv => rhs; arg 1; arg 1; rw [← insert_erase hi]
    simp only [walsh_eq, prod_insert (notMem_erase i U), sgn_flip]
    rw [← walsh_eq, walsh_flip (notMem_erase i U), walsh_eq, neg_mul]
  -- The flip preserves the mean but negates the integrand.
  have cancellation := mean_flip i (fun x => A.proj S f a x * walsh U x)
  simp_rw [componentFixed, characterNegated, mul_neg,
    ← neg_one_mul (A.proj S f a _ * _), mean_mul_left] at cancellation
  unfold coeff
  linarith

end
end HeatCube.Replicas
