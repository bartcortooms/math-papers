import QShortTarget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

/-! Parity classes of integral points in a real subspace. At a nonzero
coordinate the positive generator of the coordinate image gives one parity
bit. Subtracting a multiple of that generator reduces the dimension. -/
namespace Chow.Q.PackProof
noncomputable section
open Finset
open scoped Classical

variable {d : ℕ}

private theorem pick_pivot (U : Submodule ℝ (Row d)) (j : Fin d)
    (h : ∃ x : Vec d, realVec x ∈ U ∧ 0 < x j) :
    ∃ u : Vec d, realVec u ∈ U ∧ 0 < u j ∧
      ∀ x : Vec d, realVec x ∈ U → 0 < x j → u j ≤ x j := by
  let P (n : ℕ) := ∃ x : Vec d, realVec x ∈ U ∧ 0 < x j ∧ x j = (n : ℤ)
  have hex : ∃ n, P n := by
    obtain ⟨x, hx, hp⟩ := h
    exact ⟨(x j).toNat, x, hx, hp, (Int.toNat_of_nonneg hp.le).symm⟩
  obtain ⟨u, hu, hp, he⟩ := Nat.find_spec hex
  refine ⟨u, hu, hp, ?_⟩
  intro x hx hxj
  have hm := Nat.find_min' hex (m := (x j).toNat) ⟨x, hx, hxj, (Int.toNat_of_nonneg hxj.le).symm⟩
  omega

private theorem reduce_coord (U : Submodule ℝ (Row d)) (j : Fin d) (u : Vec d)
    (hu : realVec u ∈ U) (hp : 0 < u j)
    (hmin : ∀ x : Vec d, realVec x ∈ U → 0 < x j → u j ≤ x j)
    (x : Vec d) (hx : realVec x ∈ U) :
    realVec (x - (x j / u j) • u) ∈ U ∧ (x - (x j / u j) • u) j = 0 := by
  let y := x - (x j / u j) • u
  have hy : realVec y ∈ U := by
    have he : realVec y = realVec x - ((x j / u j : ℤ) : ℝ) • realVec u := by
      funext i
      simp [realVec, y]
    rw [he]
    exact U.sub_mem hx (U.smul_mem _ hu)
  have hj : y j = x j % u j := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, ← eq_sub_iff_add_eq.mpr (Int.emod_add_mul_ediv (x j) (u j))]
  refine ⟨hy, ?_⟩
  change y j = 0
  have hn := Int.emod_nonneg (x j) hp.ne'
  have hl := Int.emod_lt_of_pos (x j) hp
  by_contra hne
  have hm := hmin y hy (by omega)
  omega

private theorem parity_tag (n : ℕ) (U : Submodule ℝ (Row d)) (hu : Module.finrank ℝ U ≤ n) :
    ∃ f : Vec d → ℕ, (∀ x, f x < 2 ^ n) ∧
      ∀ x : Vec d, realVec x ∈ U → ∀ y : Vec d, realVec y ∈ U →
        f x = f y → ∀ i, (x i - y i) % 2 = 0 := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : ∃ j : Fin d, ∃ u : Vec d, realVec u ∈ U ∧ 0 < u j
    · obtain ⟨j, hj⟩ := h
      obtain ⟨u, hmem, hp, hmin⟩ := pick_pivot U j hj
      let V := U ⊓ LinearMap.ker (LinearMap.proj j : Row d →ₗ[ℝ] ℝ)
      have hv : V < U := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        have he : (realVec u) j = 0 := (hle hmem).2
        have : (u j : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        exact this he
      have hr := Submodule.finrank_lt_finrank_of_lt hv
      obtain ⟨f, hf, he⟩ := ih (n-1) (by omega) V (by omega)
      let q (x : Vec d) := x j / u j
      let e (x : Vec d) := x - q x • u
      have hev (x : Vec d) (hx : realVec x ∈ U) : realVec (e x) ∈ V := by
        obtain ⟨ha, hb⟩ := reduce_coord U j u hmem hp hmin x hx
        refine ⟨ha, ?_⟩
        change ((e x j : ℤ) : ℝ) = 0
        exact_mod_cast hb
      refine ⟨fun x => 2 * f (e x) + (q x % 2).toNat, ?_, ?_⟩
      · intro x
        dsimp only
        have hx := hf (e x)
        have heq : 2^n = 2^(n-1) * (2 : ℕ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        omega
      · intro x hx y hy heq i
        dsimp only at heq
        have hxy : f (e x) = f (e y) := by omega
        have hq : (q x - q y) % 2 = 0 := by omega
        have hd := he (e x) (hev x hx) (e y) (hev y hy) hxy i
        have ha : x i - y i = (e x i - e y i) + (q x - q y) * u i := by
          simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [ha, Int.add_emod, hd, Int.mul_emod, hq]
        simp
    · have hzero (x : Vec d) (hx : realVec x ∈ U) (i : Fin d) : x i = 0 := by
        have hneg : realVec (-x) ∈ U := by
          rw [show realVec (-x) = -realVec x by funext l; simp [realVec]]
          exact U.neg_mem hx
        have h₁ : ¬0 < x i := fun hi => h ⟨i, x, hx, hi⟩
        have h₂ : ¬0 < (-x) i := fun hi => h ⟨i, -x, hneg, hi⟩
        rw [Pi.neg_apply] at h₂
        omega
      refine ⟨fun _ => 0, fun _ => by positivity, ?_⟩
      intro x hx y hy _ i
      simp [hzero x hx i, hzero y hy i]

theorem parity_class (U : Submodule ℝ (Row d)) (G : Finset (Vec d)) (hG : G.Nonempty)
    (hU : ∀ x ∈ G, ∀ y ∈ G, realVec (x-y) ∈ U) :
    ∃ S : Finset (Vec d), S.Nonempty ∧ S ⊆ G ∧
      G.card ≤ 2^(Module.finrank ℝ U) * S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ i, (x i - y i) % 2 = 0 := by
  obtain ⟨f, hf, he⟩ := parity_tag _ U le_rfl
  obtain ⟨z, hz⟩ := hG
  let t (x : Vec d) := f (x - z)
  let n := 2 ^ Module.finrank ℝ U
  have ht (x : Vec d) (_ : x ∈ G) : t x ∈ range n := mem_range.mpr (hf _)
  let S (j : ℕ) := G.filter (fun x => t x = j)
  obtain ⟨j, _, hj⟩ := exists_max_image (range n) (fun k => (S k).card)
    (nonempty_range_iff.mpr (by unfold n; positivity))
  have hcard : G.card ≤ n * (S j).card := by
    calc
      _ = ∑ k ∈ range n, (S k).card := card_eq_sum_card_fiberwise ht
      _ ≤ ∑ _k ∈ range n, (S j).card := sum_le_sum hj
      _ = _ := by simp
  have hne : (S j).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, card_empty, mul_zero] at hcard
    exact (not_le_of_gt (card_pos.mpr ⟨z,hz⟩)) hcard
  refine ⟨S j, hne, filter_subset _ _, hcard, ?_⟩
  intro x hx y hy i
  obtain ⟨hxg, heq⟩ := mem_filter.mp hx
  obtain ⟨hyg, heq'⟩ := mem_filter.mp hy
  have h := he _ (hU x hxg z hz) _ (hU y hyg z hz) (heq.trans heq'.symm) i
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h

end
end Chow.Q.PackProof
