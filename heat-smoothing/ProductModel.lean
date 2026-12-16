import SlotPair
import ProductEnergy

/-!
# Energy on products from the four-sample construction

The product extension described in `products.md` replaces Walsh levels in
`heat.tex` §1, (3) (`energy`), by sums of Hoeffding components of equal order.
The main step is `groupedPair`, which transfers the selector noise identity
to these levels. With orthogonality and the selector degree bound this supplies
the data needed to invoke `productEnergyBound`.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- Level indexing for the product version of §1, (3) (`energy`).
Collect the subsets of the `m` product coordinates having cardinality `i`. -/
def group (m i : ℕ) := (univ : Finset (Finset (Fin m))).filter (fun S => S.card = i)

/-- Summation helper for the product extension of §1, (3) (`energy`).
Every subset occurs exactly once among the groups of orders 0 through `m`. -/
lemma regroup {V : Type*} [AddCommMonoid V] (F : Finset (Fin m) → V) :
    (∑ i ∈ range (m+1), ∑ S ∈ group m i, F S) = ∑ S, F S := by
  simp only [group, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by simp [card_lt S]

/-- Product replacement for a Walsh level in §1, (3) (`energy`).
Sum the Hoeffding components indexed by sets of size `i`. -/
def order (A : Independent Ω n m p) (i : ℕ) (f : ArrayFn Ω n) :=
  ∑ S ∈ group m i, A.proj S f

/-- Weighted pairing identity for the product analogue of §2, (5) (`gen`).
A weight depending only on the cardinality of the support can be applied
before or after grouping the components by order. -/
lemma regroupDot (A : Independent Ω n m p) (f g : ArrayFn Ω n) (w : ℕ → ℝ) :
    (∑ i ∈ range (m+1), dot A.law (order A i f) g * w i) =
      ∑ S, dot A.law (A.proj S f) g * w S.card := by
  rw [← regroup (fun S => dot A.law (A.proj S f) g * w S.card)]
  simp only [order, dotSum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]

/-- Product counterpart of §2, (5) (`gen`). The selector pairing at `z` equals
the product pairing at `1/4 + 3*z/4`. Taking `z = 1 - α + α*w` gives the
four-sample identity in `products.md` §1 with `δ = 3*α/4`. -/
lemma groupedPair (h : valid A f g) (z : ℝ) :
    levelPair A.law A.block f g z =
      ∑ i ∈ range (m+1), dot A.law (order A i f) g * (1/4 + 3/4*z)^i := by
  -- First expand the desired pairing as a sum over individual supports.
  rw [regroupDot A f g (fun i => (1/4 + 3/4*z)^i)]
  simp_rw [← singlePair h]
  conv_lhs => arg 3; rw [← A.decompose f h.left]
  unfold levelPair
  -- At fixed samples, each Walsh coefficient is linear in the observation.
  have splitCoefficient : ∀ a U,
      coeff ((∑ S, A.proj S f) a) U = ∑ S, coeff (A.proj S f a) U := by
    intros; simp only [coeff, sum_apply, sum_mul, mean_sum]
  simp_rw [splitCoefficient, sum_mul]
  rw [← avSum]
  congr 1; funext; rw [sum_comm]

/-- Orthogonality needed in the product analogue of §4's proof of (3) (`energy`).
Supports of different sizes differ by at least one block, so `slotOrth` applies
to each pair in one of the two orders. -/
lemma groupedOrth (hf : f ∈ A.H) {i j : ℕ} (h : i ≠ j) :
    dot A.law (order A i f) (order A j f) = 0 := by
  unfold order; rw [dotSum]
  apply sum_eq_zero
  intro S hS; rw [dotComm,dotSum]
  apply sum_eq_zero
  intro T hT
  by_cases contained : T ⊆ S
  · rw [dotComm]
    apply slotOrth hf
    intro reverseInclusion
    have sameSupport : S = T := Subset.antisymm reverseInclusion contained
    have sizeS : S.card = i := (mem_filter.mp hS).2
    have sizeT : T.card = j := (mem_filter.mp hT).2
    exact h ((sizeS.symm.trans (congrArg Finset.card sameSupport)).trans sizeT)
  · exact slotOrth hf contained

/-- Assemble the level decomposition for the product extension of §1, (3)
(`energy`). The degree condition counts blocks touched by a Walsh support,
and the replica condition is the four-sample identity of `products.md` §1. -/
def model (A : Independent Ω n m p) : Model Ω n m p where
  law := A.law
  block := A.block
  size := markSize A
  P := A.P
  H := A.H
  Q := A.Q
  part := order A
  split := by
    intro f hf a x
    have reconstruction := (regroup (fun S => A.proj S f)).trans (A.decompose f hf)
    simpa only [order,sum_apply] using congrFun (congrFun reconstruction a) x
  stable := fun f hf _ _ => A.H.sum_mem fun S _ => A.stable f hf S
  orth := fun _ hf _ _ _ _ h => groupedOrth hf h
  half := A.half
  dual := A.dual
  pq := A.pq
  hh := A.hh
  degree := by
    intro f hf i _ a U hu
    simp only [order, sum_apply, coeff, sum_mul, mean_sum]
    apply sum_eq_zero
    intro S hS
    have tooManyBlocks : S.card < (U.image A.block).card := by
      rw [(mem_filter.mp hS).2]
      exact hu
    exact localCoeff hf S a U tooManyBlocks
  replica := fun _ _ h z => groupedPair (A := A) h z

/-- Linearity step for the product version of §1, (3) (`energy`).
Move a real multiplier on the first observation outside the averaged pairing. -/
lemma dotScale (L : Law Ω) (r : ℝ) (f g : ArrayFn Ω n) :
    dot L (r • f) g = r * dot L f g := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mean_mul_left, avMul]

/-- Product interpretation of the energy in §1, (3) (`energy`).
Weighting the grouped levels by their order gives the pairing with the
Hoeffding generator `A.gen`. -/
lemma asEnergy (A : Independent Ω n m p) (f : ArrayFn Ω n) :
    energyAt (model A) f = dot A.law (A.gen f) f := by
  unfold energyAt Independent.gen
  rw [dotSum]
  simpa only [model, dotScale, mul_comm] using regroupDot A f f (fun i => (i:ℝ))

/-- Product extension of §1, (3) (`energy`), in the independent-copy formulation.
A tail in individual components is a tail in grouped levels. Applying the model
bound gives the non-strict estimate of `products.md` §3 with factor `2⁻¹⁸`
and the full, unnormalized p-moment. -/
theorem independentEnergy {d : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hf : f ∈ A.P) (ht : A.tail d f) :
    let F := fun a x => signedPower (p/2) (f a x)
    eRate d * eMoment A.law p f ≤ dot A.law (A.gen F) F := by
  intro F
  rw [← asEnergy]
  apply productEnergyBound Ω n m d p (model A) f hd hp hf
  intro i hi
  change (∑ S ∈ group m i, A.proj S f) = 0
  -- Every summand at order i < d vanishes separately by the tail hypothesis.
  apply sum_eq_zero
  intro S hS
  apply ht S
  rw [(mem_filter.mp hS).2]
  exact hi

#print axioms independentEnergy
end
end HeatCube.Replicas
