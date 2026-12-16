import DMean
import DStageTarget
import ChowSlab

/-! Removing a set of small weighted mass from the testing problem. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d h : ℕ} {p q w : Cube ι → ℝ}

theorem smaller {a b : ℕ} (h : a ≤ b) : err b ≤ err a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem Test.mono (ht : Test d p w h) {k : ℕ} (hk : h ≤ k) : Test d p w k := by
  obtain ⟨T, hp, hn, hc⟩ := ht
  exact ⟨T, hp, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega)), (smaller hk).trans hc⟩

theorem Test.transfer (ht : Test d p w h) (he : ∀ x, sgn (p x) = sgn (q x)) :
    Test d q w h := by
  obtain ⟨T, hp, hn, hc⟩ := ht
  exact ⟨T, hp, hn, by simpa only [he] using hc⟩

theorem loss_keep (H : Finset ι) (w : Cube ι → ℝ) (D : ℕ) :
    avg (fun x => w x - mask w (keep H w D) x) ≤ err D := by
  rw [← avg_cond H, ← avg_const (ι := ι) (err D)]
  refine avg_mono fun x => ?_
  have h (y : Cube ι) : keep H w D (mix H x y) ↔ err D ≤ cond H w x := by
    simp only [keep, cond_mix]
  rw [cond]
  by_cases hn : err D ≤ cond H w x
  · simp only [mask, h, hn, if_true, sub_self, avg_const]
    unfold err
    positivity
  · simp only [mask, h, if_neg hn, sub_zero]
    exact le_of_not_ge hn

private theorem lost_cost (h : ℕ) :
    err (4*h+4) * (2:ℝ)^(2*h) ≤ (err (h+1))^2 := by
  rw [err, err, div_mul_eq_mul_div, one_mul, div_pow, one_pow, div_le_div_iff₀
    (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Test.restore {P : Cube ι → Prop} (ht : Test d p (mask w P) h) (hw : wt w)
    (hl : avg (fun x => w x - mask w P x) ≤ err (4*h+4)) : Test d p w (h+1) := by
  obtain ⟨T, hp, hn, hc⟩ := ht
  refine ⟨T, hp, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
  let f (x : Cube ι) := sgn (p x) * (w x - mask w P x)
  have he : avg (fun x => f x * T x) = avg (fun x => sgn (p x) * w x * T x) -
      avg (fun x => sgn (p x) * mask w P x * T x) := by
    simp only [f, mul_sub, sub_mul, avg_sub]
  have hv : ms f ≤ err (4*h+4) := by
    refine le_trans (avg_mono fun x => ?_) hl
    have hu := hw x
    unfold f sgn mask
    split_ifs <;> nlinarith only [hu.1, hu.2]
  have hsq := (SlabProof.cauchy f T).trans
    ((mul_le_mul hv hn (show 0 ≤ ms T from
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      (by unfold err; positivity)).trans (lost_cost h))
  have hg := (abs_le.mp (le_trans (sq_le_sq.mp hsq) (abs_of_pos
    (show 0 < err (h+1) by unfold err; positivity)).le)).1
  have hh : err (h+1) = err h / 2 := by rw [err, err, div_div, pow_succ]
  linarith only [hg, he, hc, hh]

end
end Chow.Deg
