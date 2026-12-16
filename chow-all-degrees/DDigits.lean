import DDigitsRows

/-! Integer features for a terminal stage. Head monomials have range one.
Each other feature is a bounded interpolation numerator times an integral
linear form from a selected row. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace DigitProof
open Q.Joint (iline real_line size_one bound_line)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {B D : ℕ} {H : Finset ι} {F : Finset (Finset ι)}
  {p w q r : Cube ι → ℝ} {P : Cube ι → Prop}
  (Y : Frame H F w D P) (E : ↥Y.S → Entry ι) (d : ℕ)

abbrev Slots := ↥(monos H d) ⊕ Σ i : ↥Y.S, Fin (E i).n

def coeff (q : Cube ι → ℝ) : Slots Y E d → ℝ :=
  Sum.elim (fun M => mom q M.val) (fun u => (E u.1).v u.2 / Y.den u.1)

def box : Slots Y E d → ℝ :=
  Sum.elim (fun _ => 1) (fun u => rangeBound F.card * Q.vecSize ((E u.1).k u.2))

def digit (x : Cube ι) : Slots Y E d → ℤ :=
  Sum.elim (fun M => ∏ i ∈ M.val, zi (x i))
    (fun u => Y.num u.1 x * iline ((E u.1).k u.2) x)

private theorem head_cast (x : Cube ι) (M : ↥(monos H d)) :
    (digit Y E d x (.inl M) : ℝ) = chi M.val x := by
  simp [digit, chi, bit]

private theorem range_one (m : ℕ) : 1 ≤ rangeBound m :=
  one_le_pow₀ (by norm_num)

theorem box_ge (j : Slots Y E d) : 1 ≤ box Y E d j := by
  cases j with
  | inl => exact le_rfl
  | inr => exact one_le_mul_of_one_le_of_one_le (range_one _) (size_one _)

theorem digit_bound (x : Cube ι) (j : Slots Y E d) :
    |(digit Y E d x j : ℝ)| ≤ box Y E d j := by
  cases j with
  | inl M =>
    rw [head_cast, chi, abs_prod]
    have h : (∏ i ∈ M.val, |bit (x i)|) = 1 := by
      refine prod_eq_one fun i _ => ?_
      cases hx : x i <;> simp [bit, zi]
    exact h.le
  | inr u =>
    simp only [digit, box, Sum.elim_inr, Int.cast_mul, abs_mul]
    exact mul_le_mul (Y.bound _ _) (bound_line _ _) (abs_nonneg _)
      (zero_le_one.trans (range_one _))

theorem digit_poly (hd : 1 ≤ d) (hg : Generates d 1 H F q) (j : Slots Y E d) :
    Poly d (fun x => (digit Y E d x j:ℝ)) := by
  cases j with
  | inl M =>
    simp only [head_cast]
    exact Poly.term _ (mem_monos.mp M.property).2
  | inr u =>
    simp only [digit, Sum.elim_inr, Int.cast_mul, real_line]
    have hp := Y.poly (d-1) (fun _ h => (mem_monos.mp (hg.subset h)).2) u.1
    exact (hp.mul (poly_lin _)).mono (by omega)

theorem slots_bound (hs : Sound Y E q) (hh : H.card ≤ B) :
    Fintype.card (Slots Y E d) ≤ (B+1)^d + Y.S.card * (2*(D+1)) := by
  simp only [Slots, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, Fintype.card_fin]
  refine Nat.add_le_add ((monos_bound H d).trans (Nat.pow_le_pow_left (by omega) d)) ?_
  calc
    _ ≤ ∑ _i : ↥Y.S, 2*(D+1) := sum_le_sum fun i _ => (hs i).count
    _ = _ := by simp

theorem box_bound (hs : Sound Y E q) :
    (∏ j, box Y E d j) ≤ (rangeBound F.card^(2*(D+1)) * width D)^Y.S.card := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  simp only [box, Sum.elim_inl, Sum.elim_inr, prod_const_one, one_mul]
  calc
    _ ≤ ∏ _i : ↥Y.S, rangeBound F.card^(2*(D+1)) * width D := by
      refine prod_le_prod ?_ ?_
      · intro i _
        exact prod_nonneg fun j _ => zero_le_one.trans (box_ge Y E d (.inr ⟨i,j⟩))
      · intro i _
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        exact mul_le_mul (pow_le_pow_right₀ (range_one _) (hs i).count) (hs i).ranges
          (prod_nonneg fun _ _ => zero_le_one.trans (size_one _))
          (zero_le_one.trans (one_le_pow₀ (range_one _)))
    _ = _ := by simp

theorem recover (hs : Sound Y E q) (st : Tuned d 1 B D H Y.S p (mask w P) q r)
    (hg : Generates d 1 H F q) (lead : Leading)
    (hhead : ∀ x, q x = (∑ S ∈ monos H d, mom q S * chi S x) + highest 1 H q x)
    (x : Cube ι) (hx : mask w P x ≠ 0) :
    p x = residual Y E r x + ∑ j, (digit Y E d x j:ℝ) * coeff Y E d q j := by
  have hP : P x := by by_contra hn; simp [mask, hn] at hx
  have hh : (∑ M : ↥(monos H d), (digit Y E d x (.inl M):ℝ) * coeff Y E d q (.inl M)) =
      ∑ S ∈ monos H d, mom q S * chi S x := by
    rw [← sum_coe_sort (monos H d) (fun S => mom q S * chi S x)]
    exact sum_congr rfl fun M _ => by rw [head_cast]; exact mul_comm _ _
  have he (i : ↥Y.S) : (∑ l : Fin (E i).n, (digit Y E d x (.inr ⟨i,l⟩):ℝ) *
      coeff Y E d q (.inr ⟨i,l⟩)) =
      alpha Y i x * ∑ l, (iline ((E i).k l) x:ℝ) * (E i).v l := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [digit, coeff, Sum.elim_inr, Int.cast_mul, alpha]
    ring
  have hlead := lead ι d 1 D H H F q w P Y le_rfl (subset_refl _) st.main st.tail hg x hP
  have hsplit (i : ↥Y.S) := (hs i).split x
  rw [st.valid x hx, hhead x, hlead, residual, Fintype.sum_sum_type, Fintype.sum_sigma, hh]
  simp only [he, hsplit, alpha, mul_add, sum_add_distrib]
  ring

end DigitProof

open DigitProof in
theorem digitize : Q.Slope → Leading → LinearPart → DigitalCost → Digitize := by
  intro slope lead linear cost d hd
  obtain ⟨a, ha, hab, hc⟩ := cost d hd
  refine ⟨a, ha, hab, ?_⟩
  intro ι _ _ B D H F p w q r P Y hB hD st hg
  obtain ⟨hhead, part⟩ := linear ι d H q st.main st.tail
  obtain ⟨E, hs⟩ := entries Y slope hB hD st part
  have hF : F.card ≤ (B+1)^d := by
    refine (card_le_card hg.subset).trans ((monos_bound H (d-1)).trans ?_)
    exact (Nat.pow_le_pow_right (Nat.succ_pos H.card) (Nat.sub_le d 1)).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ st.size) _)
  obtain ⟨hn, hw, hr⟩ := hc B D F.card Y.S.card (Fintype.card (Slots Y E d))
    hB hD hF Y.count (slots_bound Y E d hs st.size)
  exact ⟨Slots Y E d, inferInstance, inferInstance, coeff Y E d q, box Y E d, digit Y E d,
    residual Y E r, box_ge Y E d, digit_bound Y E d, hn, (box_bound Y E d hs).trans hw,
    digit_poly Y E d hd hg, poly_residual Y E hd hg st.remainder,
    (residual_bound Y E hs st.bound).trans hr, recover Y E d hs st hg lead hhead⟩

#print axioms digitize

end
end Chow.Deg
