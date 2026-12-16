import QStageTarget
import ChowAffine
import ChowCompression

/-!
For a fixed head row, a second-moment bound allows the quadratic error
to be removed at the cost of a larger slab. Homogenize this slab with
one fresh sign, apply the short directions lemma, then drop the intercept.
-/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical

namespace SlopeProof

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ}

private lemma chebyshev (q : Cube κ → ℝ) (K : ℝ) (hk : 0 < K)
    (hq : avg (fun y => (q y)^2) ≤ K) :
    prob (fun y => K < |q y|) ≤ 1 / K := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
  rw [sq K, ← mul_assoc (1/K), one_div, inv_mul_cancel₀ hk.ne', one_mul]
  refine le_trans ?_ hq
  unfold prob avg
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro y _
  split
  next h =>
    rw [one_mul, ← sq, ← sq_abs (q y)]
    exact pow_le_pow_left₀ hk.le h.le _
  next => rw [zero_mul]; exact sq_nonneg _

private def window (D : ℕ) := 2 * (2:ℝ)^(1000*D)

private lemma affine_mass (u : ℝ) (a : κ → ℝ) (q : Cube κ → ℝ) (t : ℝ)
    (hD : 1000 ≤ D) (ht : 1 ≤ t) (hq : avg (fun y => (q y)^2) ≤ (2:ℝ)^(1000*D))
    (hm : err D ≤ prob (fun y => |u + lin a y + q y| ≤ t)) :
    err (2*D) ≤ prob (fun y => |(u + lin a y)/t/window D| ≤ 1) := by
  let K := (2:ℝ)^(1000*D)
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have hw : 0 < window D := by unfold window; positivity
  have hbad : prob (fun y => K < |q y|) ≤ err (D+1) :=
    (chebyshev _ _ (zero_lt_one.trans_le hk) hq).trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h := prob_except (fun y => |u + lin a y + q y| ≤ t)
    (fun y => |(u + lin a y)/t/window D| ≤ 1) (fun y => K < |q y|) (by
      intro y hy hp
      have hb : |q y| ≤ K := le_of_not_gt hy
      rw [abs_div, abs_div, abs_of_pos hw, abs_of_pos ht', div_le_one hw, div_le_iff₀ ht']
      have hsum : |u + lin a y| ≤ t + K := by
        have htriangle := abs_sub (u + lin a y + q y) (q y)
        rw [add_sub_cancel_right] at htriangle
        exact htriangle.trans (add_le_add hp hb)
      change |u + lin a y| ≤ 2*K*t
      linarith only [hsum, le_mul_of_one_le_left ht'.le hk,
        le_mul_of_one_le_right (zero_le_one.trans hk) ht])
  have hd : err (2*D) ≤ err (D+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have herr : err (D+1) = err D / 2 := by rw [err, err, pow_succ, div_div]
  linarith only [hm, h, hbad, hd, herr]

private def homogeneous (u : ℝ) (a : κ → ℝ) (t K : ℝ) : Option κ → ℝ :=
  fun i => Affine.weights a (-u) i / t / K

private lemma homogenize (u : ℝ) (a : κ → ℝ) (t K : ℝ) :
    prob (fun y => |lin (homogeneous u a t K) y| ≤ 1) =
      prob (fun y => |(u + lin a y)/t/K| ≤ 1) := by
  have hs (y : Cube (Option κ)) :
      |lin (homogeneous u a t K) y| = |(u + lin a (Affine.project y))/t/K| := by
    have hl : lin (homogeneous u a t K) y = lin (Affine.weights a (-u)) y / t / K := by
      simp only [lin, homogeneous, div_mul_eq_mul_div, sum_div]
    rw [hl, Affine.lin_weights, sub_neg_eq_add, add_comm _ u, abs_div, abs_div, abs_mul,
      show |bit (y none)| = 1 by cases h : y none <;> simp [bit, zi], one_mul, abs_div, abs_div]
  unfold prob
  simp only [hs]
  exact Affine.avg_project (fun y => if |(u + lin a y)/t/K| ≤ 1 then 1 else 0)

private lemma scale_bound (hD : 1000 ≤ D) :
    window D ^ 2 * ((2*D:ℕ):ℝ)^(1000*(2*D)) ≤ (D:ℝ)^(10000*D) := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
  have h1 := (show (1:ℝ) ≤ 2 by norm_num).trans hd
  have hw : window D ≤ (D:ℝ)^(1000*D+1) := by
    rw [window, ← pow_succ']
    exact pow_le_pow_left₀ (by norm_num) hd _
  have hb : ((2*D:ℕ):ℝ) ≤ (D:ℝ)^2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  calc
    _ ≤ ((D:ℝ)^(1000*D+1))^2 * ((D:ℝ)^2)^(1000*(2*D)) :=
      mul_le_mul (pow_le_pow_left₀ (by unfold window; positivity) hw _)
        (pow_le_pow_left₀ (by positivity) hb _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ h1 (by omega)

omit [DecidableEq κ] in
private lemma lengths {n : ℕ} (k : Fin n → Option κ → ℤ) :
    (∏ j, vecSize (fun i => k j (some i))) ≤ ∏ j, vecSize (k j) := by
  apply prod_le_prod
  · intro j _
    exact add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
  intro j _
  unfold vecSize
  rw [Fintype.sum_option]
  exact add_le_add_right (le_add_of_nonneg_left (abs_nonneg _)) _

omit [DecidableEq κ] in
private lemma residual (r : Option κ → ℝ)
    (hD : 1000 ≤ D) (hr : energy r ≤ ((2*D:ℕ):ℝ)^(1000*(2*D))) :
    energy (fun i => window D * r (some i)) ≤ (D:ℝ)^(10000*D) := by
  refine le_trans ?_ (scale_bound hD)
  simp only [energy, mul_pow, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [energy, Fintype.sum_option] at hr
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hr

end SlopeProof

open SlopeProof in
theorem slope : Short → Slope := by
  intro hshort κ _ _ D u a q t hD ht hq hm
  have hp := affine_mass u a q t hD ht hq hm
  rw [← homogenize u a t (window D)] at hp
  obtain ⟨n,k,v,r,hn,hk,hr,he⟩ :=
    hshort (Option κ) _ (2*D) (by omega) hp
  refine ⟨n, fun l j => k l (some j), fun l => window D * v l, fun i => window D * r (some i),
    hn, ?_, residual r hD hr, ?_⟩
  · have hw : 1 ≤ window D := one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num))
    exact ((lengths k).trans hk).trans
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw)).trans (scale_bound hD))
  · intro j
    have hh := he (some j)
    change a j / t / window D = _ at hh
    have hw : 0 < window D := by unfold window; positivity
    rw [div_eq_iff hw.ne'] at hh
    rw [hh, mul_comm _ (window D), mul_add, mul_sum]
    simp only [mul_assoc]

#print axioms Chow.Q.slope
end
end Chow.Q
