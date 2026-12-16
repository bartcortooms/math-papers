import TransferDefs
import WGram

/-! Gram estimates for the exact-matching circuit transfer. The two
laws need only match the uniform law through twice the cutoff degree. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem coeff_zero (T g : Fn ι) {J : ℕ} (S : Finset ι) (h : J < S.card) :
    coeff T g J S = 0 := if_neg (not_le.mpr h)

/-- The projection onto all characters through degree J is contractive. -/
theorem bessel {J : ℕ} {T : Fn ι} (ht : ∀ x, 0 ≤ T x) (hm : Match T (2*J)) (g : Fn ι) :
    (∑ S, (coeff T g J S)^2) ≤ ∑ x, T x * (g x)^2 := by
  let c := coeff T g J
  let h := fun x => ∑ S, c S * chi S x
  have norm : (∑ x, T x * (h x)^2) = ∑ S, (c S)^2 :=
    gram hm c (coeff_zero T g)
  have pair : (∑ x, T x * g x * h x) = ∑ S, (c S)^2 := by
    calc
      _ = ∑ S, c S * corr T g S := by
        simp only [h, corr, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by
        apply sum_congr rfl
        intro S _
        by_cases small : S.card ≤ J <;> simp [c, coeff, small, sq]
  have bound : 2 * (∑ x, T x * g x * h x) ≤
      (∑ x, T x * (g x)^2) + ∑ x, T x * (h x)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    linarith only [mul_nonneg (ht x) (sq_nonneg (g x - h x))]
  rw [pair, norm] at bound
  change (∑ S, (c S)^2) ≤ _
  linarith only [bound]

/-- The cutoff transfers a function from T to R with no increase of norm. -/
theorem kernel_norm {W k : ℕ} {φ : ℤ → ℝ} (hs : Smooth W k φ) {R T : Fn ι}
    (hr : Match R (2*(2*k+W))) (ht : ∀ x, 0 ≤ T x) (hm : Match T (2*(2*k+W)))
    (g : Fn ι) : (∑ x, R x * (K φ T g x)^2) ≤ ∑ x, T x * (g x)^2 := by
  let c := fun S : Finset ι => φ S.card * corr T g S
  have support (S : Finset ι) (h : 2*k+W < S.card) : c S = 0 := by
    unfold c
    rw [hs.vanish S.card (by omega), zero_mul]
  apply (gram hr c support).trans_le
  apply le_trans _ (bessel ht hm g)
  apply sum_le_sum
  intro S _
  by_cases small : S.card ≤ 2*k+W
  · have size := pow_le_pow_left₀ (abs_nonneg _) (hs.bounded S.card) 2
    rw [sq_abs, one_pow] at size
    unfold c coeff
    rw [if_pos small, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) size
  · rw [support S (lt_of_not_ge small)]
    simpa using sq_nonneg (coeff T g (2*k+W) S)

private theorem y_gram {J : ℕ} {R : Fn ι} (hr : Match R (2*J)) (φ : ℤ → ℝ)
    (c : Finset ι → ℝ) (hc : ∀ S, J < S.card → c S = 0) (b : ℕ) (A : Finset ι) :
    (∑ x, R x * (Y φ c b A x)^2) = ∑ S : Finset ι, if A ⊆ S then
      (c S)^2 * (PathShift.mixed φ A.card b S.card)^2 else 0 := by
  let d := fun S : Finset ι =>
    if A ⊆ S then c S * PathShift.mixed φ A.card b S.card else 0
  have support (S : Finset ι) (h : J < S.card) : d S = 0 := by simp [d, hc S h]
  have repr (x : Bits ι) : Y φ c b A x = ∑ S, d S * chi S x := by
    apply sum_congr rfl
    intro S _
    by_cases sub : A ⊆ S <;> simp [d, sub, mul_right_comm]
  simp_rw [repr]
  rw [gram hr d support]
  apply sum_congr rfl
  intro S _
  by_cases sub : A ⊆ S <;> simp [d, sub, mul_pow]

/-- Sum the energies over all marks A. Each Fourier support S pays only
for its own a-element subsets, at most binomial(2k+W,a) times. -/
theorem y_bound {W k a b : ℕ} {φ : ℤ → ℝ} (hs : Smooth W k φ) {R T : Fn ι}
    (hr : Match R (2*(2*k+W))) (ht : ∀ x, 0 ≤ T x) (hm : Match T (2*(2*k+W)))
    (g : Fn ι) (hg : (∑ x, T x * (g x)^2) ≤ 1) (hab : a+b ≤ 2*W) :
    (∑ x, R x * ∑ A : Finset ι, if A.card = a then
      (Y φ (coeff T g (2*k+W)) b A x)^2 else 0) ≤
        ((2*k+W).choose a : ℝ) * (diffBound W k a b)^2 := by
  let J := 2*k+W
  let c := coeff T g J
  let D := diffBound W k a b
  let cost := fun (A S : Finset ι) => if A ∈ S.powersetCard a then (c S)^2 * D^2 else 0
  have row (A : Finset ι) :
      (∑ x, R x * (if A.card = a then (Y φ c b A x)^2 else 0)) ≤ ∑ S, cost A S := by
    by_cases size : A.card = a
    · simp only [if_pos size]
      rw [y_gram hr φ c (coeff_zero T g) b A]
      apply sum_le_sum
      intro S _
      by_cases sub : A ⊆ S
      · have mark := mem_powersetCard.mpr ⟨sub, size⟩
        have hD := pow_le_pow_left₀ (abs_nonneg _) (hs.deriv a b hab S.card) 2
        rw [sq_abs] at hD
        unfold cost
        rw [if_pos sub, if_pos mark, size]
        exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      · simp [cost, mem_powersetCard, sub]
    · simp [cost, mem_powersetCard, size]
  have col (S : Finset ι) :
      (∑ A, cost A S) ≤ (c S)^2 * ((J.choose a : ℝ) * D^2) := by
    by_cases size : S.card ≤ J
    · have h : (S.card.choose a : ℝ) ≤ J.choose a := by
        exact_mod_cast Nat.choose_le_choose a size
      calc
        _ = (S.card.choose a : ℝ) * ((c S)^2 * D^2) := by
          unfold cost
          have eq : (univ.filter fun A => A ∈ S.powersetCard a) = S.powersetCard a := by
            ext A
            simp
          rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard]
        _ ≤ _ := (mul_le_mul_of_nonneg_right h
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)
    · have zero : c S = 0 := coeff_zero T g S (lt_of_not_ge size)
      simp [cost, zero]
  simp only [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun A _ => row A)).trans
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun S _ => col S)).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    ((bessel ht hm g).trans hg)

#print axioms bessel
#print axioms kernel_norm
#print axioms y_bound

end
end CircuitTransfer
