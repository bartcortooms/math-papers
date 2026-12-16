import DMixedFiber
import DMonos

/-! Products of old affine isolators and new affine isolators belong to
the mixed family. The count excludes all pairs of new variables. -/
namespace Chow.Deg.MixedProof
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} {H K : Finset ι}

private lemma form_sum {F : Finset (Finset ι)} {θ : Type} [Fintype θ]
    (p : θ → Cube ι → ℝ) (hp : ∀ i, ∃ a, ∀ x, form F a x = p i x) :
    ∃ a, ∀ x, form F a x = ∑ i, p i x := by
  choose a ha using hp
  refine ⟨fun j => ∑ i, a i j, ?_⟩
  intro x
  simp only [form, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => ha i x

private lemma form_single {F : Finset (Finset ι)} {S : Finset ι} (hS : S ∈ F) (c : ℝ) :
    ∃ a, ∀ x, form F a x = c * chi S x := by
  refine ⟨fun j => if j = ⟨S,hS⟩ then c else 0, ?_⟩
  intro x
  simp [form, ite_mul]

variable [DecidableEq ι]

theorem form_old (H : Finset ι) (a : ↥(monos H 1) → ℝ) (x y : Cube ι) :
    form (monos H 1) a (mix H x y) = form (monos H 1) a x := by
  refine sum_congr rfl fun j _ => congrArg (a j * ·) ?_
  refine prod_congr rfl fun i hi => ?_
  simp [mix, (mem_monos.mp j.property).1 hi]

theorem project_new (H K : Finset ι) (x y : Cube ι) :
    project (K \ H) (mix H x y) = project (K \ H) y := by
  funext i
  simp [project, mix, (mem_sdiff.mp i.property).2]

theorem form_product (hHK : H ⊆ K) (a : ↥(monos H 1) → ℝ) (b : Option ↥(K \ H) → ℝ) :
    ∃ c, ∀ x, form (mixed H K) c x =
      form (monos H 1) a x * Q.aff b (project (K \ H) x) := by
  simp only [form, Q.aff, sum_mul]
  simp only [mul_sum]
  refine form_sum (F := mixed H K) (fun i x =>
    ∑ j, (a i * chi i x) * (b j * Q.coord (project (K \ H) x) j)) ?_
  intro i
  obtain ⟨hi, hd⟩ := mem_monos.mp i.property
  refine form_sum (F := mixed H K) (fun j x =>
    (a i * chi i x) * (b j * Q.coord (project (K \ H) x) j)) ?_
  intro j
  cases j with
  | none =>
    have h : i.val ∈ mixed H K := mem_filter.mpr
      ⟨mem_monos.mpr ⟨hi.trans hHK, by omega⟩, by rw [sdiff_eq_empty_iff_subset.mpr hi]; simp⟩
    obtain ⟨c, hc⟩ := form_single h (a i * b none)
    refine ⟨c, fun x => ?_⟩
    rw [hc]
    simp only [Q.coord, Option.elim, mul_one]
    ring
  | some z =>
    obtain ⟨hz, hz'⟩ := mem_sdiff.mp z.property
    have hn : z.val ∉ i.val := fun h => hz' (hi h)
    have h : insert z.val i.val ∈ mixed H K := by
      refine mem_filter.mpr ⟨mem_monos.mpr
        ⟨insert_subset hz (hi.trans hHK), by rw [card_insert_of_notMem hn]; omega⟩, ?_⟩
      have he : insert z.val i.val \ H ⊆ {z.val} := by
        intro k hk
        obtain ⟨hk, hn'⟩ := mem_sdiff.mp hk
        exact mem_singleton.mpr ((mem_insert.mp hk).resolve_right (fun h => hn' (hi h)))
      exact (card_le_card he).trans (by simp)
    obtain ⟨c, hc⟩ := form_single h (a i * b (some z))
    refine ⟨c, fun x => ?_⟩
    rw [hc]
    simp only [Q.coord, Option.elim, project, chi, prod_insert hn]
    ring

theorem count_mixed (H K : Finset ι) :
    (mixed H K).card ≤ (H.card+1)^2 + (monos H 1).card * (K \ H).card := by
  let e (p : Finset ι × ι) := insert p.2 p.1
  let A := monos H 1 ×ˢ (K \ H)
  have hs : mixed H K ⊆ monos H 2 ∪ A.image e := by
    intro S h
    obtain ⟨hS, hn⟩ := mem_filter.mp h
    obtain ⟨hk, hd⟩ := mem_monos.mp hS
    rcases Nat.eq_zero_or_pos (S \ H).card with h₀ | hp
    · exact mem_union_left _ (mem_monos.mpr
        ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₀), hd⟩)
    obtain ⟨i, hi⟩ := card_eq_one.mp (show (S \ H).card = 1 by omega)
    have he : i ∈ S \ H := by rw [hi]; simp
    obtain ⟨hiS, hiH⟩ := mem_sdiff.mp he
    have her : S.erase i ⊆ H := by
      intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      by_contra hh
      have he' : j ∈ S \ H := mem_sdiff.mpr ⟨hj, hh⟩
      exact hne (mem_singleton.mp (hi ▸ he'))
    refine mem_union_right _ (mem_image.mpr ⟨(S.erase i, i),
      mem_product.mpr ⟨mem_monos.mpr ⟨her, ?_⟩, mem_sdiff.mpr ⟨hk hiS,hiH⟩⟩,
      insert_erase hiS⟩)
    rw [card_erase_of_mem hiS]
    omega
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (monos_bound H 2) (card_image_le.trans (card_product _ _).le)

end
end Chow.Deg.MixedProof
