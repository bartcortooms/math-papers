import Fourier

/-!
# Fourier coefficients after resampling a set of signs

Section 2, Lemma 2 (`erasure`). Both `x` and `y` range over the full cube.
`mix T x y` uses only the coordinates of `x` outside `T` and those of `y` in
`T`. This lets us use the same orthogonality and Parseval identities twice.
`rc_pair` identifies the signed mass of each intersection before grouping by size.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Section 2, Lemma 2 (`erasure`). Resample the signs in `T`, retaining the outside signs of
`x`. -/
def mix (T : Finset (Fin n)) (x y : Point n) : Point n := fun i => if i ∈ T then y i else x i

/-- Section 2, Lemma 2 (`erasure`). Factor a character into its frozen and resampled parts. -/
lemma walsh_mix (S T : Finset (Fin n)) (x y : Point n) :
    walsh S (mix T x y) = walsh (S \ T) x * walsh (S ∩ T) y := by
  rw [walsh_univ, walsh_univ, walsh_univ, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [mix, h, h']

/-- Section 2, Lemma 2 (`erasure`). Two index sets with the same inside and outside parts
coincide. -/
lemma eq_of_sdiff_inter {S S' T : Finset (Fin n)} (h1 : S \ T = S' \ T) (h2 : S ∩ T = S' ∩ T) :
    S = S' := by
  rw [← sdiff_union_inter S T, ← sdiff_union_inter S' T, h1, h2]

/-- Section 2, Lemma 2 (`erasure`). The mixed point is uniform. This recovers the original
moment of `f` after averaging restricted moments. -/
lemma mean_mix (T : Finset (Fin n)) (φ : Point n → ℝ) :
    mean (fun x => mean fun y => φ (mix T x y)) = mean φ := by
  have h : ∀ x y, φ (mix T x y) =
      ∑ S : Finset (Fin n), coeff φ S * (walsh (S \ T) x * walsh (S ∩ T) y) := by
    intro x y
    exact (inversion φ (mix T x y)).trans (sum_congr rfl fun S _ => by rw [walsh_mix])
  simp_rw [h, mean_sum, mean_mul_left, mean_mul_right]
  rw [← coeff_empty, sum_eq_single ∅]
  · simp [mean_walsh]
  · intro S _ hS
    have hne : ¬ (S \ T = ∅ ∧ S ∩ T = ∅) := by
      rintro ⟨h1, h2⟩
      exact hS (eq_of_sdiff_inter (by simpa using h1) (by simpa using h2))
    rw [mean_walsh, mean_walsh]
    by_cases h1 : S \ T = ∅
    · have h2 : S ∩ T ≠ ∅ := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  · simp

/-- Section 2, Lemma 2 (`erasure`). The Walsh coefficient at `U` in the resampled argument of
`f` with `x` fixed. -/
def rc (T : Finset (Fin n)) (f : Point n → ℝ) (U : Finset (Fin n)) (x : Point n) : ℝ :=
  coeff (fun y => f (mix T x y)) U

/-- Section 2, Lemma 2 (`erasure`). Expand the restricted coefficient over all full-cube indices
with inside part `U`. Indices `U` outside the subcube have no contributions. -/
lemma rc_eq (T : Finset (Fin n)) (f : Point n → ℝ) (U : Finset (Fin n)) (x : Point n) :
    rc T f U x = ∑ S : Finset (Fin n),
      (if S ∩ T = U then coeff f S else 0) * walsh (S \ T) x := by
  unfold rc coeff
  have h : ∀ y, f (mix T x y) * walsh U y =
      ∑ S : Finset (Fin n), (coeff f S * walsh (S \ T) x) * (walsh (S ∩ T) y * walsh U y) := by
    intro y
    rw [inversion f (mix T x y), sum_mul]
    apply sum_congr rfl
    intro S _
    rw [walsh_mix]
    unfold coeff
    ring
  simp_rw [h, mean_sum, mean_mul_left, walsh_orth]
  apply sum_congr rfl
  intro S _
  unfold coeff
  split_ifs <;> simp

/-- Section 2, Lemma 2 (`erasure`). Once the two inside parts agree,
orthogonality of the outside characters removes every off-diagonal term. -/
private lemma rc_pair_term (T : Finset (Fin n)) (f h : Point n → ℝ)
    (U S S' : Finset (Fin n)) :
    mean (fun x => ((if S ∩ T = U then coeff f S else 0) * walsh (S \ T) x) *
      ((if S' ∩ T = U then coeff h S' else 0) * walsh (S' \ T) x)) =
    if S = S' then (if S ∩ T = U then coeff f S * coeff h S else 0) else 0 := by
  have e : (fun x => ((if S ∩ T = U then coeff f S else 0) * walsh (S \ T) x) *
      ((if S' ∩ T = U then coeff h S' else 0) * walsh (S' \ T) x)) =
      fun x => ((if S ∩ T = U then coeff f S else 0) * (if S' ∩ T = U then coeff h S' else 0)) *
        (walsh (S \ T) x * walsh (S' \ T) x) :=
    funext fun _ => mul_mul_mul_comm _ _ _ _
  rw [e, mean_mul_left, walsh_orth]
  by_cases hS : S = S'
  · subst hS
    by_cases h1 : S ∩ T = U <;> simp [h1]
  · by_cases h1 : S ∩ T = U
    · by_cases h2 : S' ∩ T = U
      · have h3 : S \ T ≠ S' \ T := fun h3 => hS (eq_of_sdiff_inter h3 (h1.trans h2.symm))
        simp [hS, h3]
      · simp [hS, h2]
    · simp [hS, h1]

/-- Section 2, Lemma 2 (`erasure`). Averaging over the frozen signs yields the sum of the signed
masses for all `S` with `S ∩ T = U`. -/
lemma rc_pair (T : Finset (Fin n)) (f h : Point n → ℝ) (U : Finset (Fin n)) :
    mean (fun x => rc T f U x * rc T h U x) =
      ∑ S : Finset (Fin n), if S ∩ T = U then coeff f S * coeff h S else 0 := by
  simp_rw [rc_eq, sum_mul_sum, mean_sum, rc_pair_term T f h U]
  simp

/-- Section 2, Lemma 2 (`erasure`). Parseval in `y` turns the squared restricted coefficients
into the conditional second moment. -/
lemma rc_parseval (T : Finset (Fin n)) (f : Point n → ℝ) (x : Point n) :
    ∑ U : Finset (Fin n), rc T f U x ^ 2 = mean (fun y => f (mix T x y) ^ 2) := by
  have h := parseval (fun y => f (mix T x y)) (fun y => f (mix T x y))
  simp only [← sq] at h
  rw [h]
  rfl

end
end HeatCube
