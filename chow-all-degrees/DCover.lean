import DTailTarget

/-! The grouping argument in §3 of `degrees.md`. Scale every occurrence
count by 4t. Each light vertex then weighs at most the sample count.
Distributing the light vertices into fixed bins of twice this capacity
gives a family indexed by t-tuples of bins. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace CoverProof

variable {ι α : Type} [DecidableEq ι] {K N t R : ℕ}

/-- If the sum of the weights fits at capacity N per bin, then a greedy
assignment achieves capacity 2N. Empty bins are allowed. -/
private theorem bins (w : ι → ℕ) (S : Finset ι) (hK : 0 < K)
    (hw : ∀ i ∈ S, w i ≤ N) (hs : (∑ i ∈ S, w i) ≤ K * N) :
    ∃ B : Fin K → Finset ι, (∀ j, B j ⊆ S) ∧ (∀ i ∈ S, ∃ j, i ∈ B j) ∧
      (∀ j, (∑ i ∈ B j, w i) ≤ 2*N) ∧
      (∑ j, ∑ i ∈ B j, w i) = ∑ i ∈ S, w i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
  | @insert x S hx ih =>
    rw [sum_insert hx] at hs
    obtain ⟨B, hsub, hc, hb, hsum⟩ := ih
      (fun i hi => hw i (mem_insert_of_mem hi)) (by omega)
    have hroom : ∃ j, (∑ i ∈ B j, w i) ≤ N := by
      by_contra! h
      have hlt : (∑ _j : Fin K, N) < ∑ j, ∑ i ∈ B j, w i :=
        sum_lt_sum_of_nonempty ⟨⟨0,hK⟩, mem_univ _⟩ fun j _ => h j
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hlt
      omega
    obtain ⟨j, hj⟩ := hroom
    let B' (k : Fin K) := if k = j then insert x (B k) else B k
    have mass (k) : (∑ i ∈ B' k, w i) =
        (∑ i ∈ B k, w i) + if k = j then w x else 0 := by
      unfold B'
      split
      · rw [sum_insert (show x ∉ B k from fun h => hx (hsub k h)), add_comm]
      · rw [add_zero]
    refine ⟨B', ?_, ?_, ?_, ?_⟩
    · intro k
      unfold B'
      split
      · exact insert_subset_insert x (hsub k)
      · exact (hsub k).trans (subset_insert _ _)
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨j, by simp [B']⟩
      obtain ⟨k, hk⟩ := hc i hi
      exact ⟨k, by unfold B'; split; exact mem_insert_of_mem hk; exact hk⟩
    · intro k
      rw [mass]
      split
      next h =>
        subst k
        have := hw x (mem_insert_self _ _)
        omega
      next => rw [add_zero]; exact hb k
    · simp only [mass, sum_add_distrib, hsum, sum_ite_eq', mem_univ, if_true,
        sum_insert hx]
      exact add_comm _ _

private def count (G : Finset α) (J : α → Finset ι) (i : ι) :=
  (G.filter fun z => i ∈ J z).card

private def bad (G : Finset α) (J : α → Finset ι) (I : Finset ι) :=
  G.filter fun z => ¬ Disjoint I (J z)

private theorem total [Fintype ι] (G : Finset α) (J : α → Finset ι)
    (hJ : ∀ z ∈ G, (J z).card ≤ R) :
    (∑ i, count G J i) ≤ G.card * R := by
  calc
    _ = ∑ i, ∑ z ∈ G, if i ∈ J z then 1 else 0 := by simp [count]
    _ = ∑ z ∈ G, (J z).card := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext
      simp
    _ ≤ ∑ _z ∈ G, R := sum_le_sum hJ
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem one_bin (G : Finset α) (J : α → Finset ι) (I : Finset ι)
    (h : (∑ i ∈ I, 4*t * count G J i) ≤ 2*G.card) :
    2*t * (bad G J I).card ≤ G.card := by
  let D (i : ι) := G.filter fun z => i ∈ J z
  have hc : bad G J I ⊆ I.biUnion D := by
    intro z hz
    obtain ⟨hzG, hn⟩ := mem_filter.mp hz
    obtain ⟨i, hi, hzi⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hzG,hzi⟩⟩
  have hm : (bad G J I).card ≤ ∑ i ∈ I, count G J i :=
    (card_le_card hc).trans card_biUnion_le
  rw [← mul_sum] at h
  have hd := (Nat.mul_le_mul_left (4*t) hm).trans h
  rw [show 4*t = 2*(2*t) by ring, mul_assoc] at hd
  exact Nat.le_of_mul_le_mul_left hd (by decide)

private theorem union_good (G : Finset α) (J : α → Finset ι)
    (B : Fin t → Finset ι) (ht : 1 ≤ t)
    (hB : ∀ j, 2*t * (bad G J (B j)).card ≤ G.card) :
    G.card ≤ 2 * (G.filter fun z => Disjoint (univ.biUnion B) (J z)).card := by
  let I := univ.biUnion B
  have hsub : bad G J I ⊆ univ.biUnion (fun j => bad G J (B j)) := by
    intro z hz
    obtain ⟨hzG, hn⟩ := mem_filter.mp hz
    obtain ⟨i, hi, hzi⟩ := not_disjoint_iff.mp hn
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨j, hj,
      mem_filter.mpr ⟨hzG, not_disjoint_iff.mpr ⟨i,hij,hzi⟩⟩⟩
  have hbad : 2 * (bad G J I).card ≤ G.card := by
    refine Nat.le_of_mul_le_mul_left ?_ ht
    calc
      _ = 2*t * (bad G J I).card := by ring
      _ ≤ 2*t * ∑ j, (bad G J (B j)).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _j : Fin t, G.card := by rw [mul_sum]; exact sum_le_sum fun j _ => hB j
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsplit : (G.filter fun z => Disjoint I (J z)).card + (bad G J I).card = G.card :=
    card_filter_add_card_filter_not _
  change G.card ≤ 2 * (G.filter fun z => Disjoint I (J z)).card
  omega

end CoverProof

open CoverProof in
theorem cover : Cover := by
  intro ι α _ _ t R G J ht hR htr hG hJ
  let w (i : ι) := 4*t * count G J i
  have h4 : 4 ≤ R := by omega
  have hR0 : 0 < R := by omega
  have htotal : (∑ i, w i) ≤ R^4 * G.card := by
    unfold w
    rw [← mul_sum]
    calc
      _ ≤ 4*t * (G.card * R) := Nat.mul_le_mul_left _ (total G J hJ)
      _ = 4*t*R * G.card := by ring
      _ ≤ R^3 * G.card := Nat.mul_le_mul_right _ (by
        rw [show R^3 = R*R*R by ring]
        exact Nat.mul_le_mul_right R (Nat.mul_le_mul h4 htr))
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR0 (by decide))
  let H := univ.filter fun i => G.card < w i
  have hH : H.card ≤ R^4 := by
    refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr hG)
    calc
      _ = ∑ _i ∈ H, G.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ H, w i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, w i := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := htotal
  have hw (i) (hi : i ∈ Hᶜ) : w i ≤ G.card := by
    exact le_of_not_gt fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  obtain ⟨B, _, hcov, hmass, _⟩ := bins w Hᶜ (pow_pos hR0 4) hw
    ((sum_le_sum_of_subset (subset_univ _)).trans htotal)
  let U (f : Fin t → Fin (R^4)) := univ.biUnion fun i => B (f i)
  refine ⟨H, univ.image U, hH, ?_, ?_, ?_⟩
  · calc
      _ ≤ (univ : Finset (Fin t → Fin (R^4))).card := card_image_le
      _ = R^(4*t) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right hR0 (by omega)
  · intro S hS hdis
    let e : Fin t ≃ S := Fintype.equivOfCardEq (by simp [hS])
    have hc (j) : ∃ k, (e j).val ∈ B k :=
      hcov _ (mem_compl.mpr (disjoint_left.mp hdis (e j).property))
    choose f hf using hc
    refine ⟨U f, mem_image_of_mem _ (mem_univ _), ?_⟩
    intro i hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    have hh := hf j
    rw [hj] at hh
    exact mem_biUnion.mpr ⟨j, mem_univ _, hh⟩
  · intro I hI
    obtain ⟨f, _, rfl⟩ := mem_image.mp hI
    exact union_good G J (fun i => B (f i)) ht fun i => one_bin G J _ (hmass _)

#print axioms Chow.Deg.cover
end
end Chow.Deg
