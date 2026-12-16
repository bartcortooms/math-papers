import DLBase

/-! Orthonormality under matching product marginals.  The unweighted
Bessel bound is valid for any choice of witness, with no locality assumption
on the choice. The uniform-cube version also applies after restriction. -/

namespace DL
noncomputable section
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

theorem law_local (p : α → ℝ) (k : ℕ) : Local (law p) p k := by
  intro s _ u
  let v (i : α) (b : Bool) := if i ∈ s then u i b else 1
  let f (i : α) (b : Bool) := bm (p i) b * v i b
  have ext (x : Bits α) :
      ∏ i ∈ s, u i (x i) = ∏ i, v i (x i) := by
    rw [← prod_subset (subset_univ s) (fun i _ hi => by simp [v, hi])]
    exact prod_congr rfl fun i hi => by simp [v, hi]
  simp only [ext, law, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool) f]
  have outside (i : α) (_ : i ∈ univ) (hi : i ∉ s) : (∑ b, f i b) = 1 := by
    simp [f, bm, v, hi]
  rw [← prod_subset (subset_univ s) outside]
  apply prod_congr rfl
  intro i hi
  simp [f, bm, v, hi, add_comm]

omit [DecidableEq α] in
theorem law_nonneg (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (x : Bits α) :
    0 ≤ law p x := by
  apply prod_nonneg
  intro i _
  unfold bm
  split
  · exact (hp i).1.le
  · exact sub_nonneg.mpr (hp i).2.le

theorem local_total (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ) (hP : Local P p k) :
    ∑ x, P x = 1 := by
  simpa using hP ∅ (by simp) (fun _ _ => 1)

theorem xi_center (q : ℝ) : (1-q)*xi q false + q*xi q true = 0 := by
  norm_num [xi, bit]
  ring

theorem xi_var (q : ℝ) (hq : 0 < q ∧ q < 1) :
    (1-q)*xi q false^2 + q*xi q true^2 = 1 := by
  have h : 0 < q*(1-q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  simp only [xi, bit, Bool.false_eq_true, ↓reduceIte, div_pow, Real.sq_sqrt h.le]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h.ne']
  ring

theorem local_mean (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ)
    (_hp : ∀ i, 0 < p i ∧ p i < 1) (hP : Local P p k)
    (S : Finset α) (hS : S.card ≤ k) (hne : S.Nonempty) :
    fc P p (fun _ => 1) S = 0 := by
  simp only [fc, char, one_mul]
  rw [hP S hS (fun i => xi (p i))]
  obtain ⟨i, hi⟩ := hne
  exact prod_eq_zero hi (xi_center _)

theorem local_orthogonal (P : Bits α → ℝ) (p : α → ℝ) (k : ℕ)
    (hP : Local P p k) (z : α → Bool → ℝ)
    (center : ∀ i, (1-p i)*z i false + p i*z i true = 0)
    (var : ∀ i, (1-p i)*z i false^2 + p i*z i true^2 = 1)
    (s t : Finset α) (size : s.card + t.card ≤ k) :
    DLBessel.pair P (fun x => ∏ i ∈ s, z i (x i)) (fun x => ∏ i ∈ t, z i (x i)) =
      if s = t then 1 else 0 := by
  let u := fun (A : Finset α) i b => if i ∈ A then z i b else (1:ℝ)
  let h := fun i b => u s i b * u t i b
  have extend (x : Bits α) (A : Finset α) (ha : A ⊆ s ∪ t) :
      ∏ i ∈ A, z i (x i) = ∏ i ∈ s ∪ t, u A i (x i) := by
    rw [← prod_subset ha (fun i _ hi => by simp [u, hi])]
    exact prod_congr rfl fun i hi => by simp [u, hi]
  have eq : DLBessel.pair P (fun x => ∏ i ∈ s, z i (x i)) (fun x => ∏ i ∈ t, z i (x i)) =
      ∏ i ∈ s ∪ t, ((1-p i)*h i false + p i*h i true) := by
    rw [← hP _ ((card_union_le _ _).trans size) h]
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [extend x s subset_union_left, extend x t subset_union_right, ← prod_mul_distrib]
  rw [eq]
  split
  next he =>
    subst t
    rw [union_idempotent]
    apply prod_eq_one
    intro i hi
    simpa [h, u, hi, sq] using var i
  next hne =>
    have diff : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hsame
      exact hne (Finset.ext hsame)
    obtain ⟨i,hi⟩ := diff
    have mem : i ∈ s ∪ t := by
      rw [mem_union]
      tauto
    apply prod_eq_zero mem
    by_cases hs : i ∈ s
    · have ht : i ∉ t := fun ht => hi (iff_of_true hs ht)
      simpa [h, u, hs, ht] using center i
    · have ht := (mem_union.1 mem).resolve_left hs
      simpa [h, u, hs, ht] using center i

theorem walsh_bessel (f : Bits α → ℝ) : (∑ S : Finset α, (walsh f S)^2) ≤
    ∑ x, law (fun _ => 1/2) x * (f x)^2 := by
  let p := fun _ : α => (1:ℝ)/2
  let z := fun (S : Finset α) (x : Bits α) => ∏ i ∈ S, sgn (x i)
  have gram (S T : Finset α) : DLBessel.pair (law p) (z S) (z T) =
      if S = T then 1 else 0 := by
    exact local_orthogonal _ p _ (law_local p (S.card+T.card)) (fun _ => sgn)
      (by intros; norm_num [p, sgn]) (by intros; norm_num [p, sgn]) S T le_rfl
  have b := DLBessel.bessel (law p) f (law_nonneg _ (by intros; norm_num [p]))
    z 1 zero_lt_one gram
  simpa only [DLBessel.pair, walsh, z, p, sq, one_mul] using b

theorem masked_mass (P : Bits α → ℝ) (hn : ∀ x, 0 ≤ P x) (ht : ∑ x, P x = 1)
    (T : Bits α → Finset α) (b : Bits α → ℝ) (w i : ℕ)
    (hT : ∀ x, (T x).card ≤ w) (hb : ∀ x, |b x| ≤ 1) :
    (∑ A : Finset α, if A.card = i then ∑ x, P x * (masked T b A x)^2 else 0)
      ≤ (w.choose i : ℝ) := by
  rw [← sum_filter, sum_comm]
  calc
    _ ≤ ∑ x, (w.choose i : ℝ) * P x := by
      apply sum_le_sum
      intro x _
      let F := (univ : Finset (Finset α)).filter fun A => A.card = i
      have eq : F.filter (fun A => A ⊆ T x) = (T x).powersetCard i := by
        ext A
        simp [F, and_comm]
      calc
        _ = ∑ A ∈ F, if A ⊆ T x then P x * b x ^ 2 else 0 := by
          apply sum_congr rfl
          intro A _
          by_cases h : A ⊆ T x <;> simp [h, masked]
        _ ≤ _ := by
          rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard]
          have hc : ((T x).card.choose i : ℝ) ≤ (w.choose i : ℝ) := by
            exact_mod_cast Nat.choose_le_choose i (hT x)
          have hsq : b x ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
          exact mul_le_mul hc (mul_le_of_le_one_right (hn x) hsq)
            (mul_nonneg (hn x) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, ht, mul_one]

theorem block_bessel (P : Bits α → ℝ) (p : α → ℝ) (f : Bits α → ℝ)
    (d D : ℕ) (hp : ∀ i, 0 < p i ∧ p i < 1) (hP : Local P p (2*D))
    (hn : ∀ x, 0 ≤ P x) :
    (∑ S : Finset α, if d < S.card ∧ S.card ≤ D then (fc P p f S)^2 else 0)
      ≤ ∑ x, P x * f x ^ 2 := by
  let F := (univ : Finset (Finset α)).filter fun S => d < S.card ∧ S.card ≤ D
  let z := fun (S : ↥F) => char p S
  have gram (S T : ↥F) : DLBessel.pair P (z S) (z T) = if S = T then 1 else 0 := by
    have size : S.val.card + T.val.card ≤ 2*D := by
      rw [two_mul]
      exact add_le_add (mem_filter.mp S.property).2.2 (mem_filter.mp T.property).2.2
    simpa only [Subtype.val_inj, z, char] using local_orthogonal P p _ hP
      (fun i => xi (p i)) (fun i => xi_center _) (fun i => xi_var _ (hp i)) S.val T.val size
  have b := DLBessel.bessel P f hn z 1 zero_lt_one gram
  rw [← sum_filter, ← sum_attach]
  simpa only [DLBessel.pair, fc, z, sq, one_mul] using b

theorem first_budget (P : Bits α → ℝ) (p : α → ℝ) (T : Bits α → Finset α)
    (b : Bits α → ℝ) (d D w : ℕ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hP : Local P p (2*D)) (hn : ∀ x, 0 ≤ P x)
    (hT : ∀ x, (T x).card ≤ w) (hb : ∀ x, |b x| ≤ 1) : budget P p T b d D w 1 := by
  intro i
  rw [one_pow, one_mul]
  refine le_trans ?_ (masked_mass P hn (local_total P p (2*D) hP) T b w i hT hb)
  apply sum_le_sum
  intro A _
  by_cases h : A.card = i
  · rw [if_pos h, if_pos h]
    exact block_bessel P p _ d D hp hP hn
  · simp [h]

end
end DL
