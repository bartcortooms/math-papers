import ProductModel
import Generator

/-!
# From product energy to the generator pairing

This extends the first step of §5 of `heat.tex` to the product model of `products.md`, §3.
Each coordinate has four independent samples. Flipping one selector bit chooses a fresh
sample in that coordinate. The expected product of two differences is therefore twice
the resampling form for that coordinate. Summing over one bit per coordinate gives the
generator pairing, to which we apply the lower inequality in §4, (7) of `heat.tex`.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ} {A : Independent Ω n m p}
variable {f g : ArrayFn Ω n}

/-- Product analogue of the crossed term in §5 of `heat.tex`, proof of (1). Only the first
observation uses the flipped selector. Both observations use the same sample array. -/
def edge (L : Law Ω) (i : Fin n) (f g : ArrayFn Ω n) :=
  L.avg (fun a => mean (fun x => f a (flip i x) * g a x))

/-- For the product version of §5, (1), compute the crossed term of one Hoeffding
component. Flipping a bit in its support gives zero by centering. Outside the support
the component is unchanged. -/
lemma edgeProj (h : valid A f g) (i : Fin n) (S : Finset (Fin m)) :
    edge A.law i (A.proj S f) g =
      if A.block i ∈ S then 0 else dot A.law (A.proj S f) g := by
  unfold edge dot
  split_ifs with hs
  · rw [interchange]
    have hFlip : ∀ x, A.law.avg (fun a => A.proj S f a (flip i x) * g a x) = 0 :=
      fun x => A.center _ _ h S _ _ i hs (by simp [flip])
    simp_rw [hFlip,mean_const]
  · have hFlip : ∀ a x, A.proj S f a (flip i x) = A.proj S f a x := by
      intro a x
      apply A.depends f h.left
      intro j hj; have hji : j ≠ i := fun e => hs (e ▸ hj)
      simp [flip,hji]
    simp_rw [hFlip]

/-- Auxiliary step for §5, (1) on products. Subtracting the crossed term retains
exactly those components that involve the resampled coordinate. -/
lemma edgeDiff (h : valid A f g) (i : Fin n) :
    dot A.law f g - edge A.law i f g =
      ∑ S, if A.block i ∈ S then dot A.law (A.proj S f) g else 0 := by
  have hEdgeSum : edge A.law i (∑ S, A.proj S f) g = ∑ S, edge A.law i (A.proj S f) g := by
    simp only [edge, sum_apply, sum_mul, mean_sum, avSum]
  conv_lhs => rw [← A.decompose f h.left, dotSum, hEdgeSum, ← sum_sub_distrib]
  exact sum_congr rfl fun S _ => by rw [edgeProj h]; split_ifs <;> simp

/-- Product version of the edge expansion in §5, proof of (1). Choose one selector bit
per coordinate. The term indexed by `S` occurs once for each coordinate of `S`, giving
the generator eigenvalue `S.card`. -/
lemma asEdges (h : valid A f g) (b : Fin m → Fin n) (hb : ∀ j, A.block (b j) = j) :
    dot A.law (A.gen f) g =
      ∑ j, (dot A.law f g - edge A.law (b j) f g) := by
  simp_rw [edgeDiff h, hb]
  rw [sum_comm, Independent.gen, dotSum]
  apply sum_congr rfl; intro S _
  rw [dotScale, ← sum_filter]
  simp

/-- Full difference under a selector flip, used in the product version of §5, (1).
The factor of two from symmetrization is accounted for in `edgeForm`. -/
def diff (i : Fin n) (f : ArrayFn Ω n) : ArrayFn Ω n := fun a x => f a x - f a (flip i x)

/-- Symmetrization for the product proof of §5, (1). The uniform selector law is
invariant under a flip, so the two diagonal terms agree and the two crossed terms agree. -/
lemma edgeForm (L : Law Ω) (f g : ArrayFn Ω n) (i : Fin n) :
    dot L (diff i f) (diff i g) = 2 * (dot L f g - edge L i f g) := by
  have hSymm : ∀ a, mean (fun x => diff i f a x * diff i g a x) =
      2 * (mean (fun x => f a x * g a x) - mean (fun x => f a (flip i x)*g a x)) := by
    intro a
    have hCross := mean_flip i (fun x => f a (flip i x)*g a x)
    simp only [flip_flip] at hCross
    simp only [diff,sub_mul,mul_sub,mean_sub]
    rw [hCross, mean_flip i (fun x => f a x * g a x)]
    ring
  simp only [dot,edge,hSymm,avMul,avSub]

/-- Integrability check for averaging §4, (7) in the product proof of §5, (1).
The four products in the expanded difference all belong to the domain of the law. -/
lemma dEdge {L : Law Ω} (h : ∀ x y, (fun a => f a x * g a y) ∈ L.dom) (i : Fin n) :
    (fun a => mean (fun x => diff i f a x * diff i g a x)) ∈ L.dom := by
  apply dMean
  intro x
  simp only [diff,sub_mul,mul_sub]
  exact dSub (dSub (h _ _) (h _ _)) (dSub (h _ _) (h _ _))

/-- The signed power Φ from §4, (7) of `heat.tex`, applied to each observation. -/
def norming (p : ℝ) (f : ArrayFn Ω n) : ArrayFn Ω n := fun a x => signedPower (p-1) (f a x)

/-- Product version of the identity Φ(f) = M_b(H) before §4, (7). Passing first
through the square-integrable class puts Φ(f) in the dual class `A.Q`. -/
lemma normingMem (hp : 2 ≤ p) (hf : f ∈ A.P) : norming p f ∈ A.Q := by
  have hp0 : p ≠ 0 := by linarith
  simpa only [norming, signedPower_signedPower, show p/2*(2-2/p)=p-1 by field_simp]
    using A.dual _ (A.half _ hf)

/-- Product counterpart of Theorem 1, (1), proved as in §5 of `heat.tex`.
Use the energy rate `eRate d` from `products.md`, §3, and apply the lower bound in
§4, (7) to each resampled pair. -/
theorem independentPair {d : ℕ} (hd : 1 ≤ d) (hp : 2 ≤ p) (hf : f ∈ A.P) (ht : A.tail d f) :
    4*(p-1)/p^2 * eRate d * eMoment A.law p f ≤ dot A.law (A.gen f) (norming p f) := by
  let F := fun a x => signedPower (p/2) (f a x)
  have hF : F ∈ A.H := A.half f hf
  have hNorming := normingMem hp hf
  have hFactor : 0 ≤ 4*(p-1)/p^2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (independentEnergy hd hp hf ht) hFactor).trans ?_
  -- Use the same representative bit for both Dirichlet forms in each block.
  choose b hb using markOnto A
  rw [asEdges (A := A) (f := F) (g := F) (.inr ⟨hF,hF⟩) b hb,
    asEdges (A := A) (f := f) (g := norming p f) (.inl ⟨hf,hNorming⟩) b hb, mul_sum]
  apply sum_le_sum; intro j _
  -- Apply (7) for each pair of slots before averaging over the selectors and the law.
  have hComparison := avMono (dMul (4*(p-1)/p^2) (dEdge (A.hh _ hF _ hF) (b j)))
    (dEdge (A.pq _ hf _ hNorming) (b j)) (fun a => by
      rw [← mean_mul_left]
      exact mean_le_mean fun x => by
        simpa only [sq] using twopoint_lower hp (f a x) (f a (flip (b j) x)))
  rw [avMul] at hComparison
  change _ * dot _ (diff _ F) (diff _ F) ≤ dot _ (diff _ f) (diff _ (norming p f)) at hComparison
  -- Symmetrization contributes the same factor of two on both sides.
  rw [edgeForm,edgeForm] at hComparison
  linarith

#print axioms independentPair
end
end HeatCube.Replicas
