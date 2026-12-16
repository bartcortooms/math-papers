import ChowLowerTarget
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max

/-! Predecessors in the binary ordering of the Walsh characters. -/

namespace Chow.Lower
open Finset
variable {k : ℕ}

private lemma rank_lower (a : Fin k) : rank (Iio a) + 1 = 2 ^ a.val := by
  have hg (b : ℕ) : (∑ i ∈ range b, 2^i) + 1 = 2^b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have h := sum_map (Iio a) Fin.valEmbedding (fun i : ℕ => 2^i)
  rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range] at h
  exact (congrArg (· + 1) h.symm).trans (hg _)

private lemma rank_split (S T : Word k) : rank (S \ T) + rank (S ∩ T) = rank S := by
  unfold rank
  rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

private lemma rank_dominate {a : Fin k} {S T : Word k}
    (ha : a ∈ S) (ht : ∀ j ∈ T, j < a) : rank T < rank S := by
  have h₁ : rank T ≤ rank (Iio a) :=
    sum_le_sum_of_subset (fun j hj => mem_Iio.mpr (ht j hj))
  have h₂ : rank {a} ≤ rank S := sum_le_sum_of_subset (singleton_subset_iff.mpr ha)
  have h₃ : rank {a} = 2^a.val := by simp [rank]
  have h₄ := rank_lower a
  omega

/-- In the symmetric difference, the largest differing bit outweighs all lower bits. -/
theorem rank_injective : Function.Injective (rank (k := k)) := by
  intro S T he
  have hst := rank_split S T
  have hts := rank_split T S
  rw [inter_comm T S] at hts
  have he' : rank (S \ T) = rank (T \ S) := by omega
  let U := (S \ T) ∪ (T \ S)
  by_cases hu : U.Nonempty
  · let a := U.max' hu
    have ha : a ∈ U := U.max'_mem hu
    have hm (j) (hj : j ∈ U) : j ≤ a := U.le_max' j hj
    rcases mem_union.mp ha with hs | ht
    · refine False.elim (he'.symm.not_lt (rank_dominate hs ?_))
      intro j hj
      apply lt_of_le_of_ne (hm j (mem_union_right _ hj))
      exact ne_of_mem_of_not_mem (mem_sdiff.mp hj).1 (mem_sdiff.mp hs).2
    · refine False.elim (he'.not_lt (rank_dominate ht ?_))
      intro j hj
      apply lt_of_le_of_ne (hm j (mem_union_left _ hj))
      exact ne_of_mem_of_not_mem (mem_sdiff.mp hj).1 (mem_sdiff.mp ht).2
  · ext i
    constructor
    · exact fun hi => Classical.byContradiction fun h =>
        hu ⟨i, mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩)⟩
    · exact fun hi => Classical.byContradiction fun h =>
        hu ⟨i, mem_union_right _ (mem_sdiff.mpr ⟨hi, h⟩)⟩

private lemma visit_prefix {a b : Fin k} (hab : a < b) : visit (Iio b) := by
  have hpos : 0 < b.val := by omega
  by_cases hb : 2 ≤ b.val
  · exact Or.inl (by rw [Fin.card_Iio]; exact hb)
  · have h := rank_lower b
    rw [show b.val = 1 by omega, pow_one] at h
    exact Or.inr (by omega)

/-- Clear the least bit and fill all positions below it. If this lands on a
singleton, step back once more to skip the power of two. -/
theorem previous : Previous := by
  intro k J hJ
  have hn : J.Nonempty := card_pos.mp (by omega)
  let a := J.min' hn
  have ha : a ∈ J := J.min'_mem hn
  have hm (i) (hi : i ∈ J) : a ≤ i := J.min'_le i hi
  let U := J.erase a ∪ Iio a
  have hdis : Disjoint (J.erase a) (Iio a) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact (mem_Iio.mp hi').not_ge (hm _ (mem_of_mem_erase hi))
  have hr : rank U + 1 = rank J := by
    change rank (J.erase a ∪ Iio a) + 1 = rank J
    have hsplit : rank (J.erase a ∪ Iio a) = rank (J.erase a) + rank (Iio a) :=
      sum_union hdis
    rw [hsplit, add_assoc, rank_lower]
    exact sum_erase_add J (fun i => 2^i.val) ha
  have he := card_erase_add_one ha
  by_cases hu : 2 ≤ U.card
  · have hinter : U ∩ J = J.erase a := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiU, hiJ⟩ := mem_inter.mp hi
        rcases mem_union.mp hiU with hi' | hi'
        · exact hi'
        · exact False.elim ((mem_Iio.mp hi').not_ge (hm _ hiJ))
      · exact fun hi => mem_inter.mpr ⟨mem_union_left _ hi, mem_of_mem_erase hi⟩
    refine ⟨U, Or.inl hu, by omega, by rw [hinter, he], ?_⟩
    intro S hlo hhi _
    exact rank_injective (by omega)
  -- Here J consists of bit zero and a single higher bit b.
  have hc : U.card = (J.erase a).card + a.val := by
    rw [← Fin.card_Iio, ← card_union_of_disjoint hdis]
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (J.erase a).card = 1 by omega)
  have hb' : b ∈ J.erase a := by simp [hb]
  have hab : a < b := lt_of_le_of_ne (hm _ (mem_of_mem_erase hb')) (ne_of_mem_erase hb').symm
  have hempty : Iio a = ∅ := card_eq_zero.mp (by rw [Fin.card_Iio]; omega)
  have hU : U = {b} := by simp [U, hb, hempty]
  have hstep : rank (Iio b) + 1 = rank U := by
    rw [rank_lower, hU]
    simp [rank]
  have hinter : Iio b ∩ J = {a} := by
    have hj : J = insert a {b} := by rw [← hb, insert_erase ha]
    rw [hj]
    ext i
    simp only [mem_inter, mem_Iio, mem_insert, mem_singleton]
    constructor
    · exact fun hi => hi.2.resolve_right hi.1.ne
    · exact fun hi => ⟨hi ▸ hab, Or.inl hi⟩
  refine ⟨Iio b, visit_prefix hab, by omega, ?_, ?_⟩
  · rw [hinter, card_singleton]
    rw [hb, card_singleton] at he
    omega
  · intro S hlo hhi hs
    by_cases h : rank S = rank U
    · exact False.elim (hu ((rank_injective h) ▸ hs))
    exact rank_injective (by omega)

#print axioms rank_injective
#print axioms previous
end Chow.Lower
