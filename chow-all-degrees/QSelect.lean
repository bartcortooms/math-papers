import QSelectBasis

/-! Start with the common head states and adjoin one independent row per
new probability scale. Affine dimension bounds the number of additions. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

namespace SelectProof
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem heavy_mass (L : ℕ) (v : Cube ι → ℝ)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (hm : 8 * err L ≤ avg v) :
    2 * err L ≤ ((univ.filter (fun x => 2 * err L ≤ v x)).card:ℝ) /
      Fintype.card (Cube ι) := by
  have h : ∑ x, v x ≤ ∑ x : Cube ι,
      (2 * err L + if 2 * err L ≤ v x then (1:ℝ) else 0) := by
    refine sum_le_sum fun x _ => ?_
    split
    · exact (hv x).2.trans (le_add_of_nonneg_left (by unfold err; positivity))
    · rename_i hn
      rw [add_zero]
      exact (not_le.mp hn).le
  rw [sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul, sum_const,
    nsmul_eq_mul, mul_one] at h
  have ht := div_le_div_of_nonneg_right h
    (show (0:ℝ) ≤ Fintype.card (Cube ι) by positivity)
  rw [add_div, mul_div_cancel_left₀ _ (by positivity)] at ht
  unfold avg at hm
  have he : 0 ≤ err L := by unfold err; positivity
  linarith only [hm,ht,he]

private theorem dim_bound (L : ℕ) (A B : Finset (Cube ι))
    (hm : 2 * err L ≤ (A.card:ℝ) / Fintype.card (Cube ι))
    (hh : ∀ x ∈ A, hull B x) : Fintype.card ι + 1 ≤ B.card + L := by
  have hc : (A.card:ℝ) ≤ (2:ℝ)^B.card := by exact_mod_cast hull_bound A B hh
  have hn : (Fintype.card (Cube ι):ℝ) = (2:ℝ)^Fintype.card ι := by simp [Cube]
  rw [err, ← mul_div_assoc, mul_one, hn, div_le_div_iff₀ (by positivity) (by positivity)] at hm
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [pow_succ', pow_add]
  exact hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private theorem eq_mass (L : ℕ) (A : Finset (Cube ι))
    (hm : 2 * err L ≤ (A.card:ℝ) / Fintype.card (Cube ι))
    (a : Option ι → ℝ) (ha : ∀ x ∈ A, aff a x = 0) :
    err L ≤ prob (fun z => aff a z = 0) := by
  have he : 0 ≤ err L := by unfold err; positivity
  apply (show err L ≤ 2 * err L by linarith).trans hm |>.trans
  unfold prob avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card (show A ⊆ univ.filter (fun z => aff a z = 0) from
    fun x hx => mem_filter.mpr ⟨mem_univ _, ha x hx⟩)

private theorem first_cost {L n : ℕ} (hn : n ≤ 2^(800*L) + 1) :
    n * L ≤ 4 * level L 0 := by
  have h₀ : 0 < (2:ℕ)^(800*L) := by positivity
  have h₁ : n ≤ 4 * 2^(800*L) := by omega
  have h₂ : L ≤ 2^L := (Nat.lt_two_pow_self (n := L)).le
  have h := Nat.mul_le_mul h₁ h₂
  rw [mul_assoc, ← pow_add] at h
  rw [level, pow_zero, mul_one]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem next_cost {L : ℕ} (s : ℕ) (hL : 1000 ≤ L) :
    L ≤ level L (s+1) ∧ 2 * level L s ≤ level L (s+1) := by
  have hc : 0 < cost L := Nat.mul_pos (by omega) (by omega)
  constructor
  · unfold level
    exact (Nat.lt_two_pow_self (n := L)).le.trans
      ((Nat.pow_le_pow_right (by decide) (show L ≤ 100000 * L by omega)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  · have h : 2 ≤ 2^60 * cost L :=
      (show 2 ≤ (2:ℕ)^60 by decide).trans (Nat.le_mul_of_pos_right _ hc)
    rw [level, level, pow_succ _ s, ← mul_assoc _ (_ ^ s) _, mul_comm 2]
    exact Nat.mul_le_mul_left _ h

private structure Stage (L : ℕ) (v : Cube ι → ℝ) (B : Finset (Cube ι))
    (s : ℕ) (S : Finset (Cube ι)) (D : Cube ι → ℕ) : Prop where
  sub : B ⊆ S
  sep : separates S
  size : S.card = B.card + s
  common : ∀ x ∈ B, D x = L
  lo : ∀ x ∈ S, L ≤ D x
  total : (∑ x ∈ S, D x) ≤ 4 * level L s
  mass : ∀ x ∈ S, 2 * err (D x) ≤ v x

omit [DecidableEq ι] in
private theorem add_row {L s : ℕ} {S B : Finset (Cube ι)} {D : Cube ι → ℕ}
    {v : Cube ι → ℝ} (hL : 1000 ≤ L) (hs : Stage L v B s S D)
    (x : Cube ι) (hx : ¬hull S x) (hv : 2 * err (level L (s+1)) ≤ v x) :
    ∃ S' D', Stage L v B (s+1) S' D' := by
  have hout := outside hx
  obtain ⟨hl,hd⟩ := next_cost s hL
  let D' := fun y => if y = x then level L (s+1) else D y
  have hold (y : Cube ι) (hy : y ∈ S) : D' y = D y :=
    if_neg (fun h : y = x => hout (h ▸ hy))
  have hnew : D' x = level L (s+1) := if_pos rfl
  refine ⟨insert x S, D', fun y h => mem_insert_of_mem (hs.sub h),
    extend hs.sep hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hout, hs.size, add_assoc]
  · exact fun y hy => (hold y (hs.sub hy)).trans (hs.common y hy)
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hnew.symm ▸ hl
    · rw [hold y hy]
      exact hs.lo y hy
  · rw [sum_insert hout, hnew, sum_congr rfl hold]
    apply (Nat.add_le_add_left hs.total _).trans
    omega
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [hnew]
      exact hv
    · rw [hold y hy]
      exact hs.mass y hy

theorem select (L : ℕ) (v : Cube ι → ℝ) (hL : 1000 ≤ L)
    (hdim : Fintype.card ι ≤ 2^(800*L)) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hm : 8 * err L ≤ avg v) :
    ∃ (s : ℕ) (S : Finset (Cube ι)) (D : Cube ι → ℕ),
      Selected L s S D ∧ (∀ x ∈ S, 2 * err (D x) ≤ v x) ∧
        ∀ x, ¬hull S x → v x ≤ 2 * err (level L (s+1)) := by
  let A := univ.filter (fun x => 2 * err L ≤ v x)
  have hA : 2 * err L ≤ (A.card:ℝ) / Fintype.card (Cube ι) := heavy_mass L v hv hm
  obtain ⟨B,hB,hsep,hspan⟩ := initial_basis A
  have hdimB := dim_bound L A B hA hspan
  let G := (range (L+1)).filter (fun s => ∃ S D, Stage L v B s S D)
  have hstart : Stage L v B 0 B (fun _ => L) := by
    refine ⟨Subset.rfl, hsep, rfl, fun _ _ => rfl, fun _ _ => le_rfl, ?_,
      fun x hx => (mem_filter.mp (hB hx)).2⟩
    rw [sum_const, smul_eq_mul]
    exact first_cost ((count_rows hsep).trans (Nat.add_le_add_right hdim _))
  have hG : G.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), _, _, hstart⟩⟩
  obtain ⟨s,hg,hmax⟩ := exists_max_image G id hG
  obtain ⟨hsl,S,D,hs⟩ := mem_filter.mp hg
  have hsl' : s ≤ L := Nat.le_of_lt_succ (mem_range.mp hsl)
  refine ⟨s,S,D, ⟨hsl', count_rows hs.sep, hs.lo, hs.total, ?_⟩, hs.mass, ?_⟩
  · intro x hx
    obtain ⟨a,ha,hz⟩ := hs.sep x hx
    refine ⟨a,ha,hz,?_⟩
    by_cases h : x ∈ B
    · exact Or.inl (hs.common _ h)
    right
    apply eq_mass L A hA a
    intro y hy
    apply hspan y hy a
    intro z hzB
    exact hz z (hs.sub hzB) (fun he => h (he ▸ hzB))
  · intro x hx
    by_contra hn
    obtain ⟨T,E,ht⟩ := add_row hL hs x hx (not_le.mp hn).le
    have hc := count_rows ht.sep
    rw [ht.size] at hc
    have hmem : s+1 ∈ G := mem_filter.mpr ⟨mem_range.mpr (by omega), T,E,ht⟩
    exact Nat.not_succ_le_self s (hmax _ hmem)

end SelectProof

theorem select_span : SelectSpan := by
  intro ι _ _ L v
  exact SelectProof.select L v

#print axioms select_span

end
end Chow.Q
