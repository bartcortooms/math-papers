import DStageTarget
import DTailTarget
import DPoly

/-!
Choose a tie-free representative whose unit slab has enough probability
for the tail lemma, while its open slab removes little weight. Separate
the pure top-degree terms outside the exceptional coordinates.
-/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace InitProof
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private lemma shift (f : Cube ι → ℝ) :
    ∃ δ : ℝ, (∀ x, f x + δ ≠ 0) ∧ ∀ x, sgn (f x) = sgn (f x + δ) := by
  let halfGap (x : Cube ι) := if f x < 0 then -f x / 2 else 1
  obtain ⟨y, _, hmin⟩ := exists_min_image univ halfGap univ_nonempty
  have hp : 0 < halfGap y := by unfold halfGap; split <;> linarith
  have hn (x : Cube ι) (h : f x < 0) : f x + halfGap y < 0 := by
    have hu := hmin x (mem_univ _)
    rw [show halfGap x = -f x / 2 from if_pos h] at hu
    linarith
  refine ⟨halfGap y, ?_, ?_⟩
  · intro x
    rcases lt_or_ge (f x) 0 with h | h
    · exact (hn x h).ne
    · exact (add_pos_of_nonneg_of_pos h hp).ne'
  · intro x
    unfold sgn
    by_cases h : f x < 0
    · rw [if_pos h, if_pos (hn x h)]
    · rw [if_neg h, if_neg (by linarith)]

private lemma radius (p : Cube ι → ℝ) (hp : ∀ x, 0 < p x) (L : ℕ) :
    ∃ r : ℝ, 0 < r ∧ err L ≤ prob (fun x => p x ≤ r) ∧ prob (fun x => p x < r) ≤ err L := by
  let A := univ.filter fun y => err L ≤ prob (fun x => p x ≤ p y)
  have he : err L ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hA : A.Nonempty := by
    obtain ⟨y, _, hmax⟩ := exists_max_image univ p univ_nonempty
    refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hc : (Fintype.card (Cube ι):ℝ) ≠ 0 := by positivity
    have h (x : Cube ι) : p x ≤ p y := hmax x (mem_univ _)
    simpa [prob, avg, h, hc] using he
  obtain ⟨y, hy, hmin⟩ := exists_min_image A p hA
  refine ⟨p y, hp y, (mem_filter.mp hy).2, ?_⟩
  let U := univ.filter fun x => p x < p y
  by_cases hu : U.Nonempty
  · obtain ⟨z, hz, hmax⟩ := exists_max_image U p hu
    have hzy := (mem_filter.mp hz).2
    have eq : (fun x => p x < p y) = (fun x => p x ≤ p z) := by
      funext x
      exact propext ⟨fun h => hmax x (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun h => h.trans_lt hzy⟩
    rw [eq]
    exact le_of_not_ge (fun h => hzy.not_ge (hmin z (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · have h (x : Cube ι) : ¬p x < p y := fun hx =>
      hu ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    simp [prob, avg, h, err]

private theorem scale (p : Cube ι → ℝ) (hp : Poly d p) (L : ℕ) :
    ∃ q : Cube ι → ℝ, Poly d q ∧ (∀ x, sgn (q x) = sgn (p x)) ∧
      err L ≤ prob (fun x => |q x| ≤ 1) ∧ prob (fun x => |q x| < 1) ≤ err L := by
  obtain ⟨δ,hn,hs⟩ := shift p
  obtain ⟨r, hr, hclosed, hopen⟩ := radius (fun x => |p x + δ|) (fun x => abs_pos.mpr (hn x)) L
  refine ⟨fun x => (p x + δ)/r, ?_, ?_, ?_, ?_⟩
  · simpa only [div_eq_inv_mul] using (hp.add (Poly.const d δ)).scale r⁻¹
  · intro x
    rw [hs x]
    simp only [sgn, div_lt_iff₀ hr, zero_mul]
  · simpa only [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using hclosed
  · simpa only [abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul] using hopen

private theorem high_mass {j U L : ℕ} (hj : j ≤ L) (hu : j ≤ U)
    (p w : Cube ι → ℝ) (hw : wt w) (hm : budget j ≤ avg w)
    (ho : prob (fun x => |p x| < 1) ≤ err L) :
    err U ≤ high p w := by
  have he : err j ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have he' : 0 ≤ err j := by unfold err; positivity
  have hlow : 2 * err j ≤ avg w := by
    refine le_trans ?_ hm
    exact mul_le_mul_of_nonneg_right (by linarith) he'
  have hu' : err U ≤ err j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hu)
  have hl' : err L ≤ err j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
  have hh : avg w ≤ high p w + prob (fun x => |p x| < 1) := by
    unfold high prob avg
    rw [← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro x _
    rcases lt_or_ge (|p x|) 1 with h | h
    · rw [if_neg h.not_ge, if_pos h, zero_add]
      exact (hw x).2
    · rw [if_pos h, if_neg h.not_gt, add_zero]
  linarith only [hu', hl', hh, ho, hlow]

private lemma split_top (p : Cube ι → ℝ) (hp : Poly d p) (H : Finset ι) :
    ∃ r : Cube ι → ℝ, Poly d r ∧ ms r = tailMass d H p ∧ TailDeg (d-1) H (fun x => p x - r x) := by
  let c (S : Finset ι) := if S.card = d ∧ Disjoint S H then mom p S else 0
  refine ⟨expansion c, ?_, ?_, ?_⟩
  · apply Poly.sum univ (fun S x => c S * chi S x)
    intro S _
    by_cases h : S.card ≤ d
    · exact (Poly.term S h).scale (c S)
    · have h0 : c S = 0 := if_neg fun hs => h hs.1.le
      simpa only [h0, zero_mul] using (Poly.zero (d := d) (ι := ι))
  · rw [ms_expansion, tailMass]
    apply sum_congr rfl
    intro S _
    unfold c
    split <;> simp
  · intro S h
    have hm : mom (fun x => p x - expansion c x) S = mom p S - c S := by
      rw [← mom_expansion c S]
      simp only [mom, avg, sub_mul, sum_sub_distrib, sub_div]
    rw [hm, sub_eq_zero]
    have hc : (S \ H).card ≤ S.card := card_le_card sdiff_subset
    rcases lt_or_ge d S.card with hbig | hsmall
    · simp [c, hbig.ne', hp.out S hbig]
    · have hs : S.card = d := by omega
      have hh : S \ H = S := eq_of_subset_of_card_le sdiff_subset (by omega)
      have hd : Disjoint S H := by
        apply disjoint_left.mpr
        intro i hi
        exact (mem_sdiff.mp (show i ∈ S \ H from hh.symm ▸ hi)).2
      exact (if_pos ⟨hs,hd⟩).symm

end InitProof

theorem «initialize» : TailBound → Initialize := by
  intro ht d hd
  obtain ⟨b,hbb,hb⟩ := ht d (by omega)
  let a := 1001 * (b+1)
  have ha : 10 ≤ a := by unfold a; omega
  have hbpos : 1 ≤ 2^((d+1000)^3) := Nat.one_le_pow _ _ (by decide)
  refine ⟨a, ha, by unfold a; omega, ?_⟩
  intro ι _ _ j U p w hu hp hw hwavg
  let L := 1000+j+1
  have hL : 1000 ≤ L := by unfold L; omega
  have hj : j+1 ≤ U := by
    have hj' : j+1 ≤ a*(j+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact hj'.trans ((Nat.lt_two_pow_self (n := a*(j+1))).le.trans hu)
  have hscale : b*L ≤ a*(j+1) := by
    calc
      _ ≤ b * (1001 * (j+1)) := Nat.mul_le_mul_left b (by unfold L; omega)
      _ ≤ _ := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by unfold a; omega)
  have hbL : b*L ≤ U := hscale.trans ((Nat.lt_two_pow_self (n := a*(j+1))).le.trans hu)
  obtain ⟨p', hp', hsign, hclosed, hopen⟩ := InitProof.scale p hp L
  obtain ⟨H, hc, htail⟩ := hb ι p' L hL hp' hclosed
  obtain ⟨r, hr, he, ht'⟩ := InitProof.split_top p' hp' H
  refine ⟨H, p', fun x => p' x - r x, r, hsign, ?_⟩
  refine ⟨⟨?_, hw, hp'.sub hr, ht', hr, ?_, fun _ _ => (sub_add_cancel _ _).symm⟩, ?_⟩
  · exact hc.trans ((Nat.pow_le_pow_right (by decide) hscale).trans hu)
  · rw [he]
    exact htail.trans (pow_le_pow_right₀ (by norm_num) hbL)
  · exact InitProof.high_mass (by unfold L; omega) hj p' w hw hwavg hopen

#print axioms Chow.Deg.initialize
end
end Chow.Deg
