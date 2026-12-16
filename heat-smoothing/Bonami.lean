import Fourier
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The fourth moment bound on a subcube

Section 2, Lemma 2 (`erasure`), equation (4) (`bonami`). We keep the ambient cube
fixed and induct on the set of variables used in the Walsh expansion. Pairing
each point with its flip averages the last sign without changing dimension.
`bonami` states the square of the paper's inequality so all powers are integral.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 2, Lemma 2, (4) (`bonami`). Reverse sign `i` to implement averaging over one
coordinate. -/
def flip (i : Fin n) (x : Point n) : Point n := Function.update x i (!x i)

/-- Section 2, Lemma 2, (4) (`bonami`). The flip is an involution, so it permutes the uniform
sample. -/
lemma flip_flip (i : Fin n) (x : Point n) : flip i (flip i x) = x := by
  funext j
  unfold flip
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Section 2, Lemma 2, (4) (`bonami`). Package the flip as a change of variables in a finite
sum. -/
def flipEquiv (i : Fin n) : Point n ≃ Point n := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

/-- Section 2, Lemma 2, (4) (`bonami`). Pair each point with its flip without changing the mean.
-/
lemma mean_flip (i : Fin n) (F : Point n → ℝ) : mean (fun x => F (flip i x)) = mean F := by
  unfold mean
  congr 1
  exact Equiv.sum_comp (flipEquiv i) F

/-- Section 2, Lemma 2, (4) (`bonami`). A Walsh term omitting `i` is unchanged by the flip. -/
lemma walsh_flip {i : Fin n} {S : Finset (Fin n)} (h : i ∉ S) (x : Point n) :
    walsh S (flip i x) = walsh S x := by
  unfold walsh
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun e => h (e ▸ hj)
  simp [flip, Function.update_of_ne hji]

/-- Section 2, Lemma 2, (4) (`bonami`). The distinguished factor changes sign, cancelling the
odd powers. -/
lemma sgn_flip (i : Fin n) (x : Point n) : sgn (flip i x i) = - sgn (x i) := by
  simp only [flip, Function.update_self]
  cases x i <;> simp [sgn]

/-- Section 2, Lemma 2, (4) (`bonami`). Walsh polynomial with expansion indexed by the subsets
of `A`. -/
def lowpoly (A : Finset (Fin n)) (c : Finset (Fin n) → ℝ) (x : Point n) : ℝ :=
  ∑ U ∈ A.powerset, c U * walsh U x

/-- Section 2, Lemma 2, (4) (`bonami`). The right side of (4) for coefficients supported on
subsets of `A`. -/
def wt (A : Finset (Fin n)) (c : Finset (Fin n) → ℝ) : ℝ :=
  ∑ U ∈ A.powerset, (3 : ℝ) ^ U.card * c U ^ 2

/-- Section 2, Lemma 2, (4) (`bonami`). The weighted sum is nonnegative, as needed to remove a
square. -/
lemma wt_nonneg (A : Finset (Fin n)) (c : Finset (Fin n) → ℝ) : 0 ≤ wt A c :=
  sum_nonneg fun _ _ => by positivity

/-- Section 2, Lemma 2, (4) (`bonami`). The coefficients of the two branches do not depend on
the new sign. -/
lemma lowpoly_flip {i : Fin n} {A : Finset (Fin n)} (h : i ∉ A) (c : Finset (Fin n) → ℝ)
    (x : Point n) : lowpoly A c (flip i x) = lowpoly A c x := by
  unfold lowpoly
  apply sum_congr rfl
  intro U hU
  rw [walsh_flip (fun hiU => h (mem_powerset.mp hU hiU))]

/-- Section 2, Lemma 2, (4) (`bonami`). Split the polynomial into the terms
omitting the new index and those containing it, factoring out its sign. -/
private lemma lowpoly_insert {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (c : Finset (Fin n) → ℝ) (x : Point n) :
    lowpoly (insert i A) c x =
      lowpoly A c x + sgn (x i) * lowpoly A (fun U => c (insert i U)) x := by
  unfold lowpoly
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro U hU
  have hiU : i ∉ U := fun h => hi (mem_powerset.mp hU h)
  rw [walsh_eq, prod_insert hiU, walsh_eq]
  ring

/-- Section 2, Lemma 2, (4) (`bonami`). Each term containing the new index
acquires exactly one additional factor of three in the squared coefficient sum. -/
private lemma wt_insert {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (c : Finset (Fin n) → ℝ) :
    wt (insert i A) c = wt A c + 3 * wt A (fun U => c (insert i U)) := by
  unfold wt
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro U hU
  have hiU : i ∉ U := fun h => hi (mem_powerset.mp hU h)
  rw [card_insert_of_notMem hiU]
  ring

/-- Section 2, Lemma 2, (4) (`bonami`). The one-sign average of the fourth
power has only the two pure moments and six times the mixed moment. -/
private lemma mean_fourth_split (i : Fin n) (a b : Point n → ℝ)
    (ha : ∀ x, a (flip i x) = a x) (hb : ∀ x, b (flip i x) = b x) :
    mean (fun x => (a x + sgn (x i) * b x) ^ 4) =
      mean (fun x => a x ^ 4 + 6 * (a x ^ 2 * b x ^ 2) + b x ^ 4) := by
  have hpair : mean (fun x => (a x + sgn (x i) * b x) ^ 4) =
      mean (fun x => (1 / 2 : ℝ) * ((a x + sgn (x i) * b x) ^ 4 +
        (a (flip i x) + sgn (flip i x i) * b (flip i x)) ^ 4)) := by
    rw [mean_mul_left, mean_add, mean_flip i (fun x => (a x + sgn (x i) * b x) ^ 4)]
    ring
  rw [hpair]
  congr 1
  funext x
  rw [ha x, hb x, sgn_flip]
  have hs : sgn (x i) ^ 2 = 1 := by rw [sq]; exact sgn_mul_self _
  linear_combination (6 * a x ^ 2 * b x ^ 2 + b x ^ 4 * (sgn (x i) ^ 2 + 1)) * hs

/-- Section 2, Lemma 2, (4) (`bonami`). Cauchy–Schwarz bounds the mixed
moment by the product of the two nonnegative inductive bounds. -/
private lemma mixed_fourth_le {a b : Point n → ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : mean (fun x => a x ^ 4) ≤ u ^ 2)
    (hb : mean (fun x => b x ^ 4) ≤ v ^ 2) :
    mean (fun x => a x ^ 2 * b x ^ 2) ≤ u * v := by
  have h := mean_cs (fun x => a x ^ 2) (fun x => b x ^ 2)
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] at h
  have hs : mean (fun x => a x ^ 2 * b x ^ 2) ^ 2 ≤ (u * v) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul ha hb (mean_nonneg fun x => by positivity) (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' hs (mul_nonneg hu hv)).2

/-- Section 2, Lemma 2, (4) (`bonami`). Induct on the active coordinates to prove the squared
form for arbitrary coefficients. -/
theorem bonami_aux (A : Finset (Fin n)) :
    ∀ c : Finset (Fin n) → ℝ, mean (fun x => lowpoly A c x ^ 4) ≤ wt A c ^ 2 := by
  induction A using Finset.induction_on with
  | empty =>
    intro c
    simp only [lowpoly, wt, powerset_empty, sum_singleton, walsh_empty, mul_one, card_empty,
      pow_zero, one_mul]
    rw [mean_const]
    exact le_of_eq (by ring)
  | insert i A hi ih =>
    intro c
    let c' : Finset (Fin n) → ℝ := fun U => c (insert i U)
    have hA := ih c
    have hB := ih c'
    have hAB := mixed_fourth_le (wt_nonneg A c) (wt_nonneg A c') hA hB
    simp_rw [lowpoly_insert hi c]
    rw [wt_insert hi c,
      mean_fourth_split i (lowpoly A c) (lowpoly A c') (lowpoly_flip hi c) (lowpoly_flip hi c'),
      mean_add, mean_add, mean_mul_left]
    nlinarith [sq_nonneg (wt A c')]

/-- Section 2, Lemma 2, (4) (`bonami`). Use Walsh inversion to obtain the squared fourth moment
bound for any real function. -/
theorem bonami (φ : Point n → ℝ) :
    mean (fun x => φ x ^ 4) ≤ (∑ U : Finset (Fin n), (3 : ℝ) ^ U.card * coeff φ U ^ 2) ^ 2 := by
  have h := bonami_aux (univ : Finset (Fin n)) (coeff φ)
  have h1 : lowpoly (univ : Finset (Fin n)) (coeff φ) = φ := by
    funext x
    unfold lowpoly
    rw [powerset_univ]
    exact (inversion φ x).symm
  rw [h1] at h
  simpa [wt] using h

end
end HeatCube
