import DStageTarget
import DPoly
import DFiber

/-! A common scale on selected rows. Take the smallest feasible attained
magnitude, including one among the candidates. If it exceeds one, the
previous candidate witnesses a row with enough mass above the threshold.
Only after this argument do we subtract the weight lost through the mask. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
namespace TuneProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {d t B D : ℕ} {H : Finset ι} {p w q r : Cube ι → ℝ}

private lemma err_le {m n : ℕ} (hmn : m ≤ n) : err n ≤ err m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hmn)

private lemma err_double (n : ℕ) : 2 * err (n+1) = err n := by
  rw [err,err,pow_succ,← div_div,mul_div_cancel₀ _ (by norm_num)]

private lemma threshold (D : ℕ) (H : Finset ι) (S : Finset (Cube ι)) (v : Cube ι → ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ (∀ x ∈ S, err D ≤ prob (fun y => v (mix H x y) ≤ T)) ∧
      (T = 1 ∨ ∃ x ∈ S, prob (fun y => v (mix H x y) < T) ≤ err D) := by
  let U := insert 1 (univ.image v)
  have one : (1:ℝ) ∈ U := mem_insert_self _ _
  have incl (x) : v x ∈ U := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  let good := fun T => ∀ x ∈ S, err D ≤ prob (fun y => v (mix H x y) ≤ T)
  let A := U.filter (fun T => 1 ≤ T ∧ good T)
  have hA : A.Nonempty := by
    obtain ⟨z,hz,hmax⟩ := exists_max_image U id ⟨1,one⟩
    refine ⟨z,mem_filter.mpr ⟨hz,hmax _ one,?_⟩⟩
    intro x _
    have hu : (fun y => v (mix H x y) ≤ z) = (fun _ => True) :=
      funext fun _ => propext (iff_true_intro (hmax _ (incl _)))
    rw [hu]
    have he := err_le (Nat.zero_le D)
    simpa [prob,avg_const,err] using he
  obtain ⟨T,hT,hmin⟩ := exists_min_image A id hA
  obtain ⟨_,h1,hsmall⟩ := mem_filter.mp hT
  refine ⟨T,h1,hsmall,?_⟩
  rcases h1.eq_or_lt with he|ht
  · exact Or.inl he.symm
  right
  obtain ⟨z,hz,hmax⟩ := exists_max_image (U.filter (· < T)) id
    ⟨1, mem_filter.mpr ⟨one,ht⟩⟩
  have hn : ¬good z := by
    intro h
    exact (mem_filter.mp hz).2.not_ge
      (hmin z (mem_filter.mpr ⟨(mem_filter.mp hz).1,hmax 1 (mem_filter.mpr ⟨one,ht⟩),h⟩))
  unfold good at hn
  push_neg at hn
  obtain ⟨x,hx,hlt⟩ := hn
  refine ⟨x,hx,?_⟩
  have he : (fun y => v (mix H x y) < T) = (fun y => v (mix H x y) ≤ z) := by
    funext y
    exact propext ⟨fun h => hmax _ (mem_filter.mpr ⟨incl _,h⟩),
      fun h => lt_of_le_of_lt h (mem_filter.mp hz).2⟩
  rw [he]
  exact hlt.le

private lemma row_mass (st : Stage d t B H p w q r) (x : Cube ι) (T : ℝ) (ht : 0 < T)
    (hx : err D ≤ cond H w x)
    (hrow : prob (fun y => |q (mix H x y) + r (mix H x y)| < T) ≤ err (D+1)) :
    err (D+1+H.card) ≤ high (fun z => T⁻¹ * p z) w := by
  let f := fun z => if 1 ≤ |T⁻¹ * p z| then w z else 0
  have hn (z) : 0 ≤ f z := by unfold f; split; exact (st.weights _).1; exact le_rfl
  have hcmp : cond H w x ≤ cond H f x +
      prob (fun y => |q (mix H x y) + r (mix H x y)| < T) := by
    rw [cond,cond,prob,← avg_add]
    apply avg_mono
    intro y
    let z := mix H x y
    change w z ≤ f z + if |q z + r z| < T then 1 else 0
    by_cases hw : w z = 0
    · rw [hw]
      exact add_nonneg (hn z) (by split <;> norm_num)
    rcases lt_or_ge |q z + r z| T with h|h
    · rw [if_pos h]
      exact (st.weights z).2.trans (le_add_of_nonneg_left (hn z))
    · have hh : 1 ≤ |T⁻¹ * p z| := by
        rw [st.valid z hw,abs_mul,abs_inv,abs_of_pos ht,le_inv_mul_iff₀ ht,mul_one]
        exact h
      simp only [f,if_pos hh, if_neg h.not_gt,add_zero,le_refl]
  have hlow : err (D+1) ≤ cond H f x := by
    rw [← err_double D] at hx
    linarith only [hx,hcmp,hrow]
  have h := hlow.trans (cond_le H f hn x)
  change err _ ≤ avg f
  rw [err,pow_add _ (D+1),← div_div, div_le_iff₀ (by positivity), mul_comm (avg f)]
  exact h

private lemma masked (p : Cube ι → ℝ) (hw : wt w) (P : Cube ι → Prop)
    (hd : 1 ≤ D) (hm : err (3*D) ≤ high p w)
    (hmask : avg (fun x => w x - mask w P x) ≤ err (4*D+4)) :
    err (4*D) ≤ high p (mask w P) := by
  have hl : high p w ≤ high p (mask w P) + avg (fun x => w x - mask w P x) := by
    rw [high,high,← avg_add]
    apply avg_mono
    intro x
    by_cases h : 1 ≤ |p x|
    · simp [h]
    · have hu := (hw x).1
      by_cases hp : P x <;> simp [h,mask,hp,hu]
  have he : 2 * err (4*D) ≤ err (3*D) := by
    rw [← err_double (3*D)]
    exact mul_le_mul_of_nonneg_left (err_le (by omega)) (by norm_num)
  linarith only [hl,he,hm,hmask,err_le (show 4*D ≤ 4*D+4 by omega)]

private lemma rescale (st : Stage d t B H p w q r) (P : Cube ι → Prop) (c : ℝ)
    (hc : 0 ≤ c) (hu : c ≤ 1) :
    Basic d t B H (fun x => c * p x) (mask w P) (fun x => c * q x) (fun x => c * r x) := by
  refine ⟨st.size,?_,st.main.scale c,?_,st.remainder.scale c,?_,?_⟩
  · intro x
    unfold mask
    split
    · exact st.weights _
    · norm_num
  · intro M hM
    rw [mom_scale,st.tail M hM,mul_zero]
  · refine le_trans ?_ st.bound
    apply avg_mono
    intro x
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc hu)
  · intro x hx
    have hw : w x ≠ 0 := by intro h; simp [mask,h] at hx
    rw [st.valid x hw,mul_add]

end TuneProof

open TuneProof in
theorem tune : Tune := by
  intro ι _ _ d t B D H F p w q r P S _ hD st gen hS hmask
  obtain ⟨T,hT,hsmall,hrow⟩ := threshold (D+1) H S (fun z => |q z+r z|)
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hi : 0 < T⁻¹ := inv_pos.mpr ht
  refine ⟨fun x => T⁻¹ * p x,fun x => T⁻¹ * q x,fun x => T⁻¹ * r x,?_,
    ⟨rescale st P _ hi.le (inv_le_one_of_one_le₀ hT),?_,?_⟩,⟨gen.subset,?_⟩⟩
  · intro x
    simp only [sgn,inv_mul_lt_iff₀ ht,mul_zero]
  · refine masked _ st.weights P (by omega) ?_ hmask
    rcases hrow with rfl|⟨x,hx,h⟩
    · simpa only [inv_one,one_mul] using
        (err_le (show B ≤ 3*D by omega)).trans st.mass
    · have he : D+1+H.card ≤ 3*D := by have := st.size; omega
      exact (err_le he).trans (row_mass st x T ht (hS x hx) h)
  · intro x hx
    simp only [← mul_add,abs_mul,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht,mul_one]
    exact hsmall x hx
  · intro M hM hne
    refine gen.top M hM (fun he => hne ?_)
    rw [mom_scale,he,mul_zero]

#print axioms tune
end
end Chow.Deg
