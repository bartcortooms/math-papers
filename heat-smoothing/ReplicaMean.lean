import ExpectedProduct
import BlockErase
import Final

/-!
# Averaging over samples and selector signs

The product extension in `products.md` §1 adds an outer average over sample arrays
to the cube calculation in `heat.tex` §2, Lemma 2 (`erasure`) and (5) (`gen`).
Here `mean` averages the selector signs and `Law.avg` averages the arrays.
Linearity holds everywhere, but positivity requires membership in `Law.dom`.
Lemmas with names starting in `d` such as `dCoeff` supply these domain checks.

The last three lemmas identify the nonnegative level masses used to project
the signed power in the product version of §4's proof of (3) (`energy`).
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Product auxiliary for §2 (5) (`gen`). Move the sample average through
a finite sum, in particular the sum of Walsh coefficient products. -/
lemma avSum (L : Law Ω) (t : Finset ι) (F : ι → Ω → ℝ) :
    L.avg (fun a => ∑ i ∈ t, F i a) = ∑ i ∈ t, L.avg (F i) := by
  rw [← map_sum]; congr 1; funext; simp

/-- Product auxiliary for §2, Lemma 2 (`erasure`). Pull a fixed weight
on the left of an integrand outside the sample average. -/
lemma avMul (L : Law Ω) (c : ℝ) (F : Ω → ℝ) :
    L.avg (fun a => c * F a) = c * L.avg F := by
  exact map_smul L.avg c F

/-- Product auxiliary for §2 (5) (`gen`). Pull a fixed multiplier on
the right, such as a power of the noise parameter, outside the average. -/
lemma avRight (L : Law Ω) (c : ℝ) (F : Ω → ℝ) :
    L.avg (fun a => F a * c) = L.avg F * c := by
  simp_rw [mul_comm _ c, avMul]

/-- Product auxiliary for §4 (8) (`near`). Average the difference between
the original moment and the pairing after noise. -/
lemma avSub (L : Law Ω) (F G : Ω → ℝ) :
    L.avg (fun a => F a - G a) = L.avg F - L.avg G := map_sub L.avg F G

/-- Product auxiliary for §4, proof of (3) (`energy`). Separate the pairing
and its error terms when averaging the comparison over samples. -/
lemma avAdd (L : Law Ω) (F G : Ω → ℝ) :
    L.avg (fun a => F a + G a) = L.avg F + L.avg G := map_add L.avg F G

variable {L : Law Ω} {u v : Ω → ℝ}

/-- Domain check for the product version of §2 (5) (`gen`). Finite sums
of admissible observables remain in the domain of positivity. -/
lemma dSum (t : Finset ι) (F : ι → Ω → ℝ) (h : ∀ i ∈ t, F i ∈ L.dom) :
    (fun a => ∑ i ∈ t, F i a) ∈ L.dom := by
  convert L.dom.sum_mem h using 1
  funext; simp

/-- Domain check for the product version of §2, Lemma 2 (`erasure`).
Multiplying an observable on the left by a fixed scalar preserves the domain. -/
lemma dMul (c : ℝ) (h : u ∈ L.dom) : (fun a => c*u a) ∈ L.dom := L.dom.smul_mem c h

/-- Domain check for the product version of §2 (5) (`gen`). Right scalar
multiplication preserves the domain, including for Walsh and noise factors. -/
lemma dRight (c : ℝ) (h : u ∈ L.dom) : (fun a => u a*c) ∈ L.dom := by
  simp_rw [mul_comm _ c]; exact dMul c h

/-- Domain check for the product version of §4, proof of (3) (`energy`).
The sum of two admissible terms in the pairing estimate is admissible. -/
lemma dAdd (hu : u ∈ L.dom) (hv : v ∈ L.dom) :
    (fun a => u a + v a) ∈ L.dom := L.dom.add_mem hu hv

/-- Domain check for the product version of §4 (8) (`near`). A difference
of admissible observables, such as the loss due to noise, is admissible. -/
lemma dSub (hu : u ∈ L.dom) (hv : v ∈ L.dom) :
    (fun a => u a - v a) ∈ L.dom := L.dom.sub_mem hu hv

/-- Product auxiliary for §2, Lemma 2 (`erasure`), and §4 (8) (`near`).
Apply positivity to the difference to average a pointwise inequality on the domain. -/
lemma avMono (hu : u ∈ L.dom) (hv : v ∈ L.dom) (h : ∀ a, u a ≤ v a) :
    L.avg u ≤ L.avg v := by
  rw [← sub_nonneg, ← map_sub]
  exact L.pos _ (L.dom.sub_mem hv hu) (fun a => sub_nonneg.mpr (h a))

variable {f g : ArrayFn Ω n}

/-- Product auxiliary for §2, Lemma 2 (`erasure`). If each fixed selector
gives an admissible observation, the mean over selectors is admissible too. -/
lemma dMean (h : ∀ x, (fun a => f a x) ∈ L.dom) :
    (fun a => mean (f a)) ∈ L.dom := by
  simp only [mean, div_eq_mul_inv]
  exact dRight _ (dSum _ (fun x a => f a x) (fun x _ => h x))

/-- Product auxiliary for §2 (5) (`gen`). Expand a product of two Walsh
coefficients as a double selector mean. The two selectors may differ, which
explains the cross-product hypothesis for every pair `x, y`. -/
lemma dCoeff (h : ∀ x y, (fun a => f a x * g a y) ∈ L.dom) (S : Finset (Fin n)) :
    (fun a => coeff (f a) S * coeff (g a) S) ∈ L.dom := by
  simp only [coeff, ← mean_mul_right, ← mean_mul_left]
  refine dMean (fun x => dMean (fun y => ?_))
  convert dRight (walsh S y * walsh S x) (h y x) using 1; funext; ring

/-- Product version of the domain check for §2 (5) (`gen`). The whole
pairing is admissible when the exponent counts distinct blocks touched by `S`. -/
lemma dPair (h : ∀ x y, (fun a => f a x * g a y) ∈ L.dom)
    (B : Fin n → Fin m) (z : ℝ) :
    (fun a => ∑ S, (coeff (f a) S * coeff (g a) S) * z ^ (S.image B).card) ∈ L.dom :=
  dSum _ _ (fun S _ => dRight _ (dCoeff h S))

/-- Product auxiliary for §4 (8) (`near`). The real pairing averaged over
selectors and arrays is symmetric, so the level decomposition can enter either slot. -/
lemma dotComm (L : Law Ω) (f g : ArrayFn Ω n) : dot L f g = dot L g f := by
  unfold dot; simp_rw [mul_comm (f _ _) (g _ _)]

/-- Product auxiliary for §4, proof of (3) (`energy`). Split a finite sum
in the first slot of the pairing to isolate its level contributions. -/
lemma dotSum (L : Law Ω) (t : Finset ι) (F : ι → ArrayFn Ω n) (g : ArrayFn Ω n) :
    dot L (∑ i ∈ t, F i) g = ∑ i ∈ t, dot L (F i) g := by
  simp only [dot, sum_apply, sum_mul, mean_sum, avSum]

/-- Product auxiliary for §1 (3) (`energy`). The selector mean of the square
of an observation in `M.H` belongs to the domain of the sample law. -/
lemma dSq (hf : f ∈ M.H) :
    (fun a => mean (fun x => f a x ^ 2)) ∈ M.law.dom := by
  simp only [sq]; exact dMean (fun x => M.hh f hf f hf x x)

/-- Product auxiliary for §1 (3) (`energy`). The averaged squared norm of
an observation in `M.H` is nonnegative by positivity on the domain. -/
lemma dotPos (hf : f ∈ M.H) : 0 ≤ dot M.law f f := by
  unfold dot; simp only [← sq]
  exact M.law.pos _ (dSq hf) (fun _ => mean_nonneg (fun _ => sq_nonneg _))

/-- Product auxiliary for §1 (3) (`energy`). Write the selector moment of
order `p` as the mean square of the signed power of order `p/2` to check its domain. -/
lemma dMom (hf : f ∈ M.P) : (fun a => moment p (f a)) ∈ M.law.dom := by
  simpa only [signedPower_sq, moment] using dSq (M.half _ hf)

/-- Product analogue of Parseval in §4, proof of (3) (`energy`).
Pairing level `i` with the full observation gives its own squared norm
because all other levels are orthogonal to it. -/
lemma partSelf (hf : f ∈ M.H) {i : ℕ} (hi : i ≤ m) :
    dot M.law (M.part i f) f = dot M.law (M.part i f) (M.part i f) := by
  have hDecomposition : ∑ j ∈ range (m+1), M.part j f = f := by
    funext a x; simpa only [sum_apply] using M.split f hf a x
  -- Expand the full observation in the first slot and retain only level i.
  rw [dotComm]
  conv_lhs => arg 2; rw [← hDecomposition]
  rw [dotSum, sum_eq_single i]
  · intro j hj hji
    exact M.orth _ hf j (by simpa using hj) i hi hji
  · simp [hi]

/-- Product auxiliary for §4 (8) (`near`). Each level mass is nonnegative,
so an upper estimate for the loss on that level can be summed against it. -/
lemma partPos (hf : f ∈ M.H) {i : ℕ} (hi : i ≤ m) : 0 ≤ dot M.law (M.part i f) f :=
  (dotPos (M.stable _ hf i hi)).trans_eq (partSelf hf hi).symm

/-- Product analogue of Parseval in §4, proof of (3) (`energy`). Summing
the level masses over orders zero through `m` recovers the full squared norm. -/
lemma partSum (hf : f ∈ M.H) :
    (∑ i ∈ range (m+1), dot M.law (M.part i f) f) = dot M.law f f := by
  rw [← dotSum]
  congr 1; funext a x; simpa only [sum_apply] using M.split f hf a x
end
end HeatCube.Replicas
