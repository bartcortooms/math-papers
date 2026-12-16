import DLeadingTarget
import DPoly
import DMonos
import DMean

/-! Removing the highest tail terms and identifying the linear part on a fiber. -/
namespace Chow.Deg
noncomputable section
open Finset

theorem drop_top : DropTop := by
  intro ι _ _ d t H K q ht hHK hq htail
  have hm (S : Finset ι) :
      mom (fun x => q x - highest t K q x) S =
        mom q S - (if (S \ K).card = t then mom q S else 0) := by
    calc
      _ = mom q S - mom (highest t K q) S := by simp only [mom, sub_mul, avg_sub]
      _ = _ := by rw [highest, mom_expansion]
  refine ⟨hq.sub ?_, ?_, ?_⟩
  · refine Poly.sum univ (fun S x =>
      (if (S \ K).card = t then mom q S else 0) * chi S x) ?_
    intro S _
    by_cases h : S.card ≤ d
    · exact Poly.scale _ (Poly.term S h)
    · simp only [hq.out S (not_le.mp h), ite_self, zero_mul]
      exact Poly.zero
  · intro S h
    simp [hm, htail S h]
  · intro S h
    by_cases he : (S \ K).card = t
    · rw [hm, if_pos he, sub_self]
    have hsub : S \ K ⊆ S \ H := by
      intro i hi
      obtain ⟨hs,hk⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hs, fun hh => hk (hHK hh)⟩
    have hg : t < (S \ H).card := lt_of_lt_of_le (by omega) (card_le_card hsub)
    rw [hm, if_neg he, sub_zero, htail S hg]

namespace DropProof
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {p : Cube ι → ℝ} {H : Finset ι}

private theorem split_one (hp : Poly d p) (ht : TailDeg 1 H p) (x : Cube ι) :
    p x = (∑ S ∈ monos H d, mom p S * chi S x) + highest 1 H p x := by
  have hm : monos H d = univ.filter (fun S : Finset ι => S ⊆ H ∧ S.card ≤ d) := by
    ext S
    simp [mem_monos]
  refine (congrFun hp.expand x).trans ?_
  rw [hm, sum_filter, highest, expansion, expansion, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hd : S.card ≤ d
  · rcases Nat.eq_zero_or_pos (S \ H).card with h₀ | hpos
    · have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₀)
      simp [hd, hsub, h₀]
    · have hn : ¬ S ⊆ H := fun h =>
        (Nat.ne_of_gt hpos) (card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr h))
      by_cases h₁ : (S \ H).card = 1
      · simp [hn, h₁]
      · simp [ht S (by omega)]
  · simp [hp.out S (not_le.mp hd)]

/-- On an affine function, one free variable leaves no room for any head variables. -/
private theorem highest_affine (hp : Poly 1 p) (H : Finset ι) (x y : Cube ι) :
    highest 1 H p (mix H x y) = purePart 1 H p y := by
  unfold highest purePart expansion
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : 1 < S.card
  · simp [hp.out S hs]
  rcases S.eq_empty_or_nonempty with he | hne
  · subst S
    simp
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (not_lt.mp hs) (card_pos.mpr hne))
  by_cases hi : i ∈ H
  · have he := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hi)
    simp [he, hi]
  · have he : ({i} : Finset ι) \ H = {i} := by
      ext j
      simp
      rintro rfl
      exact hi
    simp [he, hi, chi, mix]

private theorem pure_linear (H : Finset ι) (p : Cube ι → ℝ) (y : Cube ι) :
    purePart 1 H p y = lin (fun i => if i ∉ H then mom p {i} else 0) y := by
  simp only [purePart, expansion, lin, ite_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun i _ => ({i} : Finset ι)) ?_ ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ j _ hij
    simpa using hij
  · intro S hS
    obtain ⟨hs, hd⟩ := (mem_filter.mp hS).2
    obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    exact ⟨i, by simpa using hd, rfl⟩
  · intro i _
    simp [chi]

end DropProof
open DropProof

theorem linear_part : FiberPoly → LinearPart := by
  intro hf ι _ _ d H q hq htail
  refine ⟨split_one hq htail, ?_⟩
  intro x
  let p := fiber H q x
  have hp : Poly 1 p := hf ι d 1 H q hq htail x
  have ht : TailDeg 1 H p := fun S hs => hp.out S (hs.trans_le (card_le_card sdiff_subset))
  refine ⟨fun i => if i ∉ H then mom p {i} else 0, ∑ S ∈ monos H 1, mom p S * chi S x,
    ?_, pure_linear H p⟩
  intro y
  have he : p y = p (mix H x y) := by
    apply congrArg q
    funext i
    by_cases hi : i ∈ H <;> simp [mix, hi]
  refine he.trans ((split_one hp ht (mix H x y)).trans ?_)
  rw [highest_affine hp, pure_linear]
  refine congrArg (· + _) (sum_congr rfl fun S hS => congrArg (mom p S * ·) ?_)
  refine prod_congr rfl fun i hi => ?_
  simp [mix, (mem_monos.mp hS).1 hi]

#print axioms Chow.Deg.drop_top
#print axioms Chow.Deg.linear_part

end
end Chow.Deg
