import QFinalTarget
import Mathlib.Logic.Equiv.Prod

/-! Pull a detecting quadratic back to the original coordinates and apply
the low-degree moment inequality. -/

namespace Chow.Q
noncomputable section
open Finset

variable {ι κ θ α : Type}

private lemma reindex_poly {T : Cube α → ℝ} (hT : Poly T) (e : α ≃ θ) :
    Poly (fun z : Cube θ => T (z ∘ e)) := by
  induction hT with
  | basic i j =>
    have hc (z : Cube θ) (k : Option α) : coord (z ∘ e) k = coord z (k.map e) := by
      cases k <;> rfl
    simp only [hc]
    exact Poly.basic _ _
  | add _ _ hp hq => exact hp.add hq
  | scale a _ hp => exact hp.scale a

private def pull (e : ι ⊕ κ ≃ θ) (T : Cube ι → Cube κ → ℝ) (z : Cube θ) : ℝ :=
  flatten T (z ∘ e)

private lemma pull_placed (e : ι ⊕ κ ≃ θ) (T : Cube ι → Cube κ → ℝ)
    (x : Cube ι) (y : Cube κ) : pull e T (placed e x y) = T x y := by
  have h : placed e x y ∘ e = Sum.elim x y := by
    funext j
    simp [placed]
  rw [pull, h]
  rfl

variable [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma mean_placed (e : ι ⊕ κ ≃ θ) (f : Cube θ → ℝ) :
    mean2 (fun x y => f (placed e x y)) = avg f := by
  let E : Cube ι × Cube κ ≃ Cube θ := (Equiv.sumArrowEquivProdArrow ι κ Bool).symm.trans
    (e.arrowCongr (Equiv.refl Bool))
  unfold mean2 avg
  rw [← sum_div, div_div, mul_comm (Fintype.card (Cube κ) : ℝ),
    ← Fintype.sum_prod_type' (fun x y => f (placed e x y)), ← Fintype.card_congr E,
    Fintype.card_prod, Nat.cast_mul]
  exact congrArg (fun s : ℝ => s / _) (Fintype.sum_equiv E _ _ fun _ => rfl)

private lemma avg_half (f : Cube θ → ℝ) :
    avg (fun z => f z / 2) = avg f / 2 := by
  unfold avg
  rw [← sum_div, div_right_comm]

/-- The detector sees half of the label difference. Its nonzero correlation
ensures that cancelling the square norm of the pulled-back test is valid. -/
private theorem from_detector (dual : Duality) (e : ι ⊕ κ ≃ θ) (D : Cube θ → ℝ)
    (W T : Cube ι → Cube κ → ℝ) (hT : paired T)
    (hW : ∀ x y, W x y = D (placed e x y) / 2) (δ : ℝ)
    (hpos : 0 < mean2 (fun x y => W x y * T x y))
    (hdet : δ^2 * mean2 (fun x y => (T x y)^2) ≤ (mean2 (fun x y => W x y * T x y))^2) :
    δ^2 ≤ params D := by
  let U := pull e T
  have hp : Poly U := reindex_poly hT e
  have hnorm : mean2 (fun x y => (T x y)^2) = avg (fun z => (U z)^2) := by
    rw [← mean_placed e]
    simp only [U, pull_placed]
  have hcorr : mean2 (fun x y => W x y * T x y) = avg (fun z => D z * U z) / 2 := by
    rw [← avg_half, ← mean_placed e]
    simp only [U, hW, pull_placed, div_mul_eq_mul_div]
  rw [hcorr] at hpos
  rw [hcorr, hnorm] at hdet
  have hub := dual θ D U hp
  have hu : 0 < avg (fun z => (U z)^2) := by
    have hnonneg : 0 ≤ avg (fun z => (U z)^2) :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    by_contra hn
    rw [le_antisymm (not_lt.mp hn) hnonneg, mul_zero] at hub
    exact (sq_pos_of_pos (show 0 < avg (fun z => D z * U z) by linarith only [hpos])).not_ge hub
  apply le_of_mul_le_mul_right _ hu
  exact hdet.trans (le_trans (by nlinarith only [sq_nonneg (avg (fun z => D z * U z))]) hub)

private lemma signed_mass (p g : ℝ) (hg : |g| ≤ 1) :
    (0 ≤ |sgn p - g| / 2 ∧ |sgn p - g| / 2 ≤ 1) ∧
      sgn p * (|sgn p - g| / 2) = (sgn p - g) / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hg
  unfold sgn
  split
  · rw [abs_of_nonpos (show -1 - g ≤ 0 by linarith)]
    constructor
    · constructor <;> linarith
    · ring
  · rw [abs_of_nonneg (show 0 ≤ 1 - g by linarith)]
    constructor
    · constructor <;> linarith
    · ring

private lemma upper_mass (P w : Cube θ → ℝ) (hw : ∀ z, w z ≤ 1) :
    avg w ≤ avg (fun z => if 1 ≤ |P z| then w z else 0) +
      prob (fun z => |P z| < 1) := by
  unfold prob avg
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (by positivity)
  rcases lt_or_ge (|P z|) 1 with h | h
  · simpa [h, h.not_ge] using hw z
  · simp [h, h.not_gt]

private theorem normalized_bound (select : Choose) (detect : Detect) (dual : Duality)
    (L : ℕ) (hL : 1000 ≤ L) (P g : Cube θ → ℝ) (hg : ∀ z, |g z| ≤ 1)
    (hn : ∀ z, P z ≠ 0) (hsmall : prob (fun z => |P z| < 1) ≤ err L)
    (e : ι ⊕ κ ≃ θ) (u : Option ι × Option ι → ℝ) (a : κ → Option ι → ℝ)
    (q : Cube κ → ℝ) (hdim : Fintype.card ι ≤ 2^(800*L)) (hq : smallQuad L q)
    (hmodel : ∀ x y, P (placed e x y) = model u a q x y)
    (hmass : 32 / (2 : ℝ)^L ≤ avg (fun z => |sgn (P z) - g z|)) :
    (err (level L (L+1)))^2 ≤ params (fun z => sgn (P z) - g z) := by
  let D := fun z => sgn (P z) - g z
  let W := fun z => |D z| / 2
  let w := fun x y => W (placed e x y)
  have hunit (z) : 0 ≤ W z ∧ W z ≤ 1 := (signed_mass (P z) (g z) (hg z)).1
  have hw (x y) : 0 ≤ w x y ∧ w x y ≤ 1 := hunit _
  have he : 0 ≤ err L := by unfold err; positivity
  have hwavg : 16 * err L ≤ avg W := by
    change 16 * err L ≤ avg (fun z => |sgn (P z) - g z| / 2)
    rw [avg_half, err, le_div_iff₀ (by norm_num)]
    rw [show 16 * (1 / (2 : ℝ)^L) * 2 = 32 / 2^L by ring]
    exact hmass
  have hm : 8 * err L ≤ mean2 w := by
    rw [show mean2 w = avg W from mean_placed e W]
    linarith only [he, hwavg]
  have hh : err L ≤ mean2 (fun x y => if 1 ≤ |model u a q x y| then w x y else 0) := by
    simp only [← hmodel, w]
    rw [mean_placed e (fun z => if 1 ≤ |P z| then W z else 0)]
    linarith only [upper_mass P W (fun z => (hunit z).2), hsmall, hwavg, he]
  have hne (x y) : model u a q x y ≠ 0 := by rw [← hmodel]; exact hn _
  obtain ⟨s, S, Drow, t, hstrat⟩ :=
    select ι κ L (model u a q) w hL hdim hw hm hne hh
  obtain ⟨T, hT, hpos, hdet⟩ :=
    detect ι κ L s u a q S Drow t w hL hdim hq hw hstrat
  have hW (x y) : sgn (model u a q x y) * w x y = D (placed e x y) / 2 := by
    rw [← hmodel]
    exact (signed_mass _ _ (hg _)).2
  exact from_detector dual e D (fun x y => sgn (model u a q x y) * w x y)
    T hT hW _ hpos hdet

theorem finish :
    Normalize → Head → Split → Choose → Detect → Duality → ExpectedQuadratic.Robust := by
  intro normalize head separate select detect dual L hL θ _ _ c a M g hdiag hsymm hg D hmass
  obtain ⟨c', a', M', hvalid, hn, hsign, hclosed, hopen⟩ :=
    normalize θ L c a M hL ⟨hdiag, hsymm⟩
  obtain ⟨H, hcard, hquad⟩ := head θ c' a' M' L hL hvalid hclosed
  obtain ⟨ι, κ, _, _, _, _, e, u, v, q, hdim, hq, hmodel⟩ :=
    separate θ L c' a' M' H hL hvalid hcard hquad
  have hbit (b : Bool) : bit b = ExpectedQuadratic.signBit b := by cases b <;> simp [bit, zi,
    ExpectedQuadratic.signBit]
  have hd : D = fun z => sgn (score c' a' M' z) - g z := by
    funext z
    rw [← hsign]
    simp only [D, ExpectedQuadratic.threshold, score, quad, lin, sgn, hbit]
  rw [hd] at hmass ⊢
  have bound := normalized_bound select detect dual L hL (score c' a' M') g hg hn hopen
    e u v q hdim hq hmodel hmass
  simpa only [ExpectedQuadratic.chowSq, ExpectedQuadratic.mean, params, avg, hbit,
    ExpectedQuadratic.precision, err, level, cost] using bound

#print axioms finish

end
end Chow.Q
