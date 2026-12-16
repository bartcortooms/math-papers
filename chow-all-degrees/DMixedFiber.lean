import DRowsTarget
import QSelectBasis

/-! Project a set of good continuations to the new coordinates. Each
coordinate omitted by a spanning affine family costs a bit of density. -/
namespace Chow.Deg.MixedProof
noncomputable section
open Finset
open scoped Classical

variable {ι : Type}

def project (Z : Finset ι) (x : Cube ι) : Cube ↥Z := fun i => x i

variable [DecidableEq ι] [Fintype ι]

private lemma projection (Z : Finset ι) (A : Finset (Cube ι)) :
    A.card ≤ (A.image (project Z)).card * 2^Zᶜ.card := by
  let e : ↥A → ↥(A.image (project Z)) × Cube ↥(Zᶜ) := fun x =>
    (⟨project Z x, mem_image_of_mem _ x.property⟩, project Zᶜ x)
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Z
    · exact congrFun (congrArg (fun z => z.1.val) h) ⟨j,hj⟩
    · exact congrFun (congrArg Prod.snd h) ⟨j,mem_compl.mpr hj⟩
  simpa only [Fintype.card_coe, Fintype.card_prod, Cube, Fintype.card_fun,
    Fintype.card_bool] using Fintype.card_le_of_injective e he

private lemma count_good (f : Cube ι → ℝ) (D B : ℕ) (hB : D+1 ≤ B)
    (hf : ∀ x, f x ≤ 1) (hm : err D ≤ avg f) :
    Fintype.card (Cube ι) ≤ (univ.filter fun x => err B ≤ f x).card * 2^(D+1) := by
  let A := univ.filter (fun x => err B ≤ f x)
  have hle : err B ≤ err (D+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hB)
  have h : avg f ≤ avg (fun x => (if x ∈ A then 1 else 0) + err (D+1)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      exact (hf x).trans (le_add_of_nonneg_right (by unfold err; positivity))
    · rw [if_neg hx, zero_add]
      exact (le_of_not_ge (fun he => hx (mem_filter.mpr ⟨mem_univ _, he⟩))).trans hle
  have havg : avg (fun x => (if x ∈ A then 1 else 0) + err (D+1)) =
      (A.card : ℝ) / Fintype.card (Cube ι) + err (D+1) := by
    simp [avg, sum_add_distrib, add_div]
  rw [havg] at h
  have he : err D = 2 * err (D+1) := by unfold err; rw [pow_succ]; field_simp
  have hr : err (D+1) ≤ (A.card : ℝ) / Fintype.card (Cube ι) := by
    linarith only [hm, h, he]
  rw [err, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hr
  exact_mod_cast hr

theorem fiber (Z : Finset ι) (f : Cube ι → ℝ) (D B : ℕ) (hB : D+1 ≤ B)
    (hf : ∀ x, f x ≤ 1) (hm : err D ≤ avg f) :
    ∃ T : Finset (Cube ↥Z), Q.SelectProof.separates T ∧ Z.card ≤ T.card + (D+1) ∧
      ∀ z ∈ T, ∃ y, project Z y = z ∧ err B ≤ f y := by
  let A := univ.filter (fun x => err B ≤ f x)
  obtain ⟨T, ht, hs, hh⟩ := Q.SelectProof.initial_basis (A.image (project Z))
  refine ⟨T, hs, ?_, ?_⟩
  · have hc : 2^(Fintype.card ι) ≤ 2^(T.card + Zᶜ.card + (D+1)) := by
      rw [pow_add, pow_add]
      have ha := count_good f D B hB hf hm
      rw [show Fintype.card (Cube ι) = 2^Fintype.card ι by
        simp only [Cube, Fintype.card_fun, Fintype.card_bool]] at ha
      exact ha.trans (Nat.mul_le_mul_right _ ((projection Z A).trans
        (Nat.mul_le_mul_right _ (Q.SelectProof.hull_bound _ _ hh))))
    have hc' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
    have hz := card_add_card_compl Z
    omega
  · intro z hz
    obtain ⟨y, hy, he⟩ := mem_image.mp (ht hz)
    exact ⟨y, he, (mem_filter.mp hy).2⟩

end
end Chow.Deg.MixedProof
