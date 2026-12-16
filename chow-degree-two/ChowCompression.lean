import ChowBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two lattice counts cancel after restricting the score constraints
to a high-probability set. The resulting replacement preserves the clipped
score on every good input. -/
namespace Chow
noncomputable section
open Finset
variable {ι : Type} [Fintype ι]

private theorem combine_energy (r w : ι → ℝ) (L : ℕ) (hL : 1000 ≤ L)
    (hr : energy r ≤ (2:ℝ)^(20*L)) (hw : energy w ≤ (L:ℝ)^(150*L)) :
    energy (fun i => r i + w i) ≤ (L:ℝ)^(200*L) := by
  have h4 : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have h2 : (2 : ℝ) ≤ L := by linarith
  have h1 : (1 : ℝ) ≤ L := by linarith
  have hr' : energy r ≤ (L:ℝ)^(150*L) :=
    hr.trans ((pow_le_pow_left₀ (by norm_num) h2 _).trans (pow_le_pow_right₀ h1 (by omega)))
  calc
    energy (fun i => r i + w i) ≤ ∑ i, (2 * (r i)^2 + 2 * (w i)^2) := by
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (r i - w i)]
    _ = 2 * energy r + 2 * energy w := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ 4 * (L:ℝ)^(150*L) := by linarith
    _ ≤ (L:ℝ)^(150*L + 1) := by rw [pow_succ']; gcongr
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

theorem clipped_sum {r v u K : ℝ} (hr : |r| + 1 ≤ K)
    (hu : (|v| ≤ K → u = v) ∧ (K ≤ v → K ≤ u) ∧ (v ≤ -K → u ≤ -K)) :
    (|r + v| ≤ 1 → r + u = r + v) ∧ (1 ≤ r + v → 1 ≤ r + u) ∧
        (r + v ≤ -1 → r + u ≤ -1) := by
  have h := abs_le.mp (show |r| ≤ K - 1 by linarith)
  by_cases hv : |v| ≤ K
  · rw [hu.1 hv]
    exact ⟨fun _ => rfl, id, id⟩
  all_goals
    simp only [abs_le, not_and, not_le] at hv
    by_cases hmin : -K ≤ v
    · have hpos := hu.2.1 (hv hmin).le
      refine ⟨?_,?_,?_⟩
      · intro h'
        exfalso
        linarith [(abs_le.mp h').2, hv hmin]
      · intro
        linarith
      · intro
        exfalso
        linarith [hv hmin]
    · have hneg := hu.2.2 (le_of_not_ge hmin)
      refine ⟨?_,?_,?_⟩
      · intro h'
        exfalso
        linarith [(abs_le.mp h').1]
      · intro
        exfalso
        linarith
      · intro
        linarith

variable [DecidableEq ι]

theorem prob_except (p q bad : Cube ι → Prop) (h : ∀ x, ¬bad x → p x → q x) :
    prob p ≤ prob q + prob bad := by
  classical
  unfold prob avg
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases hb : bad x
  · simp only [if_pos hb]
    split_ifs <;> norm_num
  by_cases hp : p x
  · simp [hb, hp, h x hb hp]
  simp only [if_neg hb, if_neg hp]
  split_ifs <;> norm_num

theorem compress_core :
    Anti → Reduction → Frame → Typical → Clip → Counting → Determinants → Cramer →
    Compression := by
  intro anti reduce frame typical clip count determinants cramer ι _ _ a L hL hp
  obtain ⟨d,B,v,r,hd,hB,hsmall,hr,hdecomp⟩ := reduce ι a L hL hp (anti ι a L hL hp)
  obtain ⟨V,_,he,hpV⟩ := frame ι L d B hL hd hsmall
  obtain ⟨S,bad,hS,hVS,hbad,hlow,hgood⟩ := typical ι L d B V r hL hd hB hr he
  let K := (2:ℝ)^(20*L)
  obtain ⟨u,A,hA,hAS,hnear,htight,hclip⟩ := clip d S v K hS (by unfold K; positivity)
  obtain ⟨H,hHA,_,hsize⟩ := count d A hA
  have hm : err L / 2 ≤ prob (fun x => view B x ∈ A) := by
    have le := prob_except (fun x => |lin a x| ≤ 1) (fun x => view B x ∈ A) bad (by
      intro x hx ha
      obtain ⟨hs,hr'⟩ := hgood x hx
      apply hnear _ hs
      rw [hdecomp x] at ha
      rcases abs_le.mp ha with ⟨ha₁,ha₂⟩
      unfold K
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (lin r x), neg_le_abs (lin r x)])
    linarith
  have hdet := determinants ι L d B A H V hL hd hpV hsize hm
  have hwn := cramer ι L d B H V u hL hd he (fun i => hVS _ (hAS (hHA i)))
    (fun i => htight _ (hHA i)) hdet
  refine ⟨fun i => r i + liftW B u i, bad, combine_energy _ _ _ hL hr hwn, hbad, ?_⟩
  intro x hx
  obtain ⟨hs,hr'⟩ := hgood x hx
  have hw : lin (fun i => r i + liftW B u i) x = lin r x + eval (view B x) u := by
    rw [← lin_liftW]
    simp only [lin, add_mul, sum_add_distrib]
  rw [hw, hdecomp x]
  exact clipped_sum hr' (hclip _ hs)

#print axioms compress_core
end
end Chow
