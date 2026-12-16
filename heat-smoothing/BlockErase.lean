import AffineThin

/-!
# Erasing blocks of selector bits

In the four-sample construction of `products.md` §1 each selector consists
of two signs. The random set of §2, Lemma 2 (`erasure`) of `heat.tex` now
marks whole blocks of signs. The Walsh support `S` meets the blocks in
`S.image B`, so we must count blocks rather than individual signs.

For a fixed mark set, group the masses by marked blocks and apply the
restriction bound on the signs. Each marked block has cost at most
`3² = 9` in (4) (`bonami`), hence expected cost `1 + 8*δ`.
-/

namespace HeatCube
open Finset
noncomputable section
variable {n : ℕ}

/-- Auxiliary to §2, Lemma 2 (`erasure`). After grouping by the restricted
support `U = S ∩ T`, merging these groups by the statistic `(a U).card`
can only decrease the sum of absolute masses. -/
lemma groupLevels {m : ℕ} (a : Finset (Fin n) → Finset (Fin m)) (T : Finset (Fin n)) (μ : Finset (Fin n) → ℝ) :
    ∑ l ∈ range (m + 1), |∑ S : Finset (Fin n), if (a (S ∩ T)).card = l then μ S else 0| ≤
      ∑ U : Finset (Fin n), |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0| := by
  have regroup : ∀ l : ℕ, (∑ S : Finset (Fin n), if (a (S ∩ T)).card = l then μ S else 0) =
      ∑ U : Finset (Fin n), if (a U).card = l then
        (∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0) else 0 := by
    intro l
    have indicatorSum : ∀ U : Finset (Fin n), (if (a U).card = l then
        (∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0) else 0) =
        ∑ S : Finset (Fin n), if (a U).card = l then (if S ∩ T = U then μ S else 0) else 0 := by
      intro U
      by_cases h : (a U).card = l <;> simp [h]
    simp_rw [indicatorSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [sum_eq_single (S ∩ T)]
    · simp
    · intro U _ hU
      simp [Ne.symm hU]
    · simp
  -- Take absolute values after grouping, then count each U at its unique level.
  calc ∑ l ∈ range (m + 1), |∑ S : Finset (Fin n), if (a (S ∩ T)).card = l then μ S else 0|
      ≤ ∑ l ∈ range (m + 1), ∑ U : Finset (Fin n), if (a U).card = l then
          |∑ S : Finset (Fin n), if S ∩ T = U then μ S else 0| else 0 := by
        apply sum_le_sum
        intro l _
        rw [regroup l]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun U _ => ?_))
        split_ifs <;> simp
    _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro U _
        simp [card_lt (a U)]

variable {m : ℕ}

/-- Pull the marks of §2, Lemma 2 (`erasure`) back along the block map `B`. -/
def markSet (B : Fin n → Fin m) (T : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter (fun i => B i ∈ T)

/-- Auxiliary to §2, Lemma 2 (`erasure`). Restricting signs to marked
blocks and taking their block image gives exactly the marked part of the image. -/
lemma mark_image (B : Fin n → Fin m) (T : Finset (Fin m)) (S : Finset (Fin n)) :
    (S ∩ markSet B T).image B = S.image B ∩ T := by
  ext i
  simp [markSet, and_comm]
  aesop

/-- Block version of the signed measure in §2, Lemma 2 (`erasure`).
Sum the masses of supports having the same set of touched blocks. -/
def pushMass (B : Fin n → Fin m) (μ : Finset (Fin n) → ℝ) (U : Finset (Fin m)) :=
  ∑ S, if S.image B = U then μ S else 0

/-- Auxiliary to §2, equation (5) (`gen`). Evaluate any test of a block
set against the original signed measure by composing the test with `image B`. -/
lemma markSum (B : Fin n → Fin m) (μ : Finset (Fin n) → ℝ) (t : Finset (Fin m) → ℝ) :
    ∑ U, pushMass B μ U * t U = ∑ S, μ S * t (S.image B) := by
  unfold pushMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp [ite_mul]

/-- Auxiliary to §2, Lemma 2 (`erasure`). Express the mass at level `l`
for a fixed set of marked blocks as a sum over Walsh supports of signs. -/
lemma markLevels (B : Fin n → Fin m) (μ : Finset (Fin n) → ℝ) (T : Finset (Fin m)) (l : ℕ) :
    (∑ U, if (U ∩ T).card = l then pushMass B μ U else 0) =
      ∑ S, if ((S ∩ markSet B T).image B).card = l then μ S else 0 := by
  simpa only [mark_image, mul_ite, mul_one, mul_zero] using
    markSum B μ (fun U => if (U ∩ T).card = l then 1 else 0)

/-- Block version of §2, Lemma 2 (`erasure`), used in `products.md` §1.
For each fixed sample array, Young's inequality separates the input moment
and the squared coefficients of the test with weights `(1+8*δ)^|B(S)|`.
The two terms can be averaged without normalizing the individual arrays. -/
lemma blockErase {p q s : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) (hsq : s*q=2)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f g : Point n → ℝ) (B : Fin n → Fin m)
    (hB : ∀ S : Finset (Fin n), S.card ≤ 2*(S.image B).card) :
    ∑ l ∈ range (m+1),
      |nuδ (pushMass B (fun S => coeff f S * coeff (fun z => signedPower s (g z)) S)) δ l| ≤
      moment p f / p + (∑ S : Finset (Fin n), (1+8*δ)^(S.image B).card * coeff g S ^ 2) / q := by
  have hq0 : 0 < q := hpq.symm.pos
  let μ := fun S => coeff f S * coeff (fun z => signedPower s (g z)) S
  have fixedMarks : ∀ T : Finset (Fin m),
      ∑ l ∈ range (m+1), |∑ U, if (U ∩ T).card = l then pushMass B μ U else 0| ≤
        moment p f / p + (∑ S : Finset (Fin n), (9:ℝ)^((S.image B) ∩ T).card * coeff g S ^ 2) / q := by
    intro T
    simp_rw [markLevels]
    refine (groupLevels (fun U => U.image B) (markSet B T) μ).trans ?_
    unfold μ
    simp_rw [← rc_pair]
    refine (perT hp hpq hsq (markSet B T) f g).trans ?_
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hq0.le
    apply sum_le_sum
    intro S _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    -- Bonami counts signs. The block size bound converts this to powers of nine.
    have sizeBound := hB (S ∩ markSet B T)
    rw [mark_image] at sizeBound
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) sizeBound).trans_eq ?_
    rw [pow_mul]
    norm_num
  -- Average over the random set of marked blocks, moving absolute values inside.
  calc
    _ ≤ ∑ l ∈ range (m+1), ∑ T, wδ δ T *
        |∑ U, if (U ∩ T).card = l then pushMass B μ U else 0| := by
      apply sum_le_sum
      intro l _
      unfold nuδ
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun T _ => ?_))
      rw [abs_mul, abs_of_nonneg (wδ_nonneg h0 h1 T)]
    _ = ∑ T, wδ δ T * ∑ l ∈ range (m+1),
        |∑ U, if (U ∩ T).card = l then pushMass B μ U else 0| := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ T, wδ δ T * (moment p f / p +
        (∑ S : Finset (Fin n), (9:ℝ)^((S.image B) ∩ T).card * coeff g S ^ 2) / q) :=
      sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (fixedMarks T) (wδ_nonneg h0 h1 T)
    -- Each touched block contributes 1 with probability 1−δ and 9 with probability δ.
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      rw [← sum_mul, sum_w, one_mul]
      congr 1
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      simp_rw [← mul_assoc]
      rw [← sum_mul, sum_w_pow]
      congr 2
      ring

end
end HeatCube
