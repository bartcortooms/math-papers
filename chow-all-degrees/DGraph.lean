import DGraphSub
import ChowSlab

/-! The near-hyperplane step. Fold the weight along one coordinate.
Self-adjointness of folding transfers the test back, and the discarded
mass costs at most half the guaranteed correlation. -/
namespace Chow.Deg
noncomputable section
open Finset AntiProof
open scoped Classical

namespace Graph

private lemma err_le {m n : ℕ} (h : m ≤ n) : err n ≤ err m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma err_next (j : ℕ) : err (j+1) = err j / 2 := by
  rw [err, err, pow_succ]
  field_simp

private lemma budget_pos (j : ℕ) : 0 < budget j := by
  have hl : err j ≤ 1 := by simpa [err] using (err_le (Nat.zero_le j))
  exact mul_pos (by linarith : 0 < 3 - err j) (by unfold err; positivity)

private lemma budget_step {j U : ℕ} (hU : 2*(j+1)+10 ≤ U) :
    budget j ≤ 2 * (budget (j+1) - err (6*U)) := by
  have h : err (6*U) ≤ err (j+1)^2 := by
    unfold err
    rw [div_pow, one_pow, ← pow_mul]
    exact err_le (show (j+1)*2 ≤ 6*U by omega)
  unfold budget
  rw [err_next] at h ⊢
  linarith only [h]

private lemma loss_step {U : ℕ} (hU : 2 ≤ U) :
    err (6*U) * (2:ℝ)^(2*(U+1)) ≤ err (U+1)^2 := by
  unfold err
  rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j U : ℕ}

private lemma avg_add (f g : Cube ι → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_mono {f g : Cube ι → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

private lemma avg_flip (i : ι) (f : Cube ι → ℝ) :
    avg (fun x => f (toggle i x)) = avg f := by
  unfold avg
  rw [(toggle_bij i).sum_comp f]

private def folded (i : ι) (u : Cube ι → ℝ) (x : Cube ι) :=
  u x + u (toggle i x)

private def inside (a : Option ι → ℝ) (w : Cube ι → ℝ) (x : Cube ι) :=
  if Q.aff a x = 0 then w x else 0

private def outside (a : Option ι → ℝ) (w : Cube ι → ℝ) (x : Cube ι) :=
  if Q.aff a x = 0 then 0 else w x

omit [DecidableEq ι] in
private lemma decomp (a : Option ι → ℝ) (w : Cube ι → ℝ) (x : Cube ι) :
    w x = inside a w x + outside a w x := by
  unfold inside outside
  split <;> simp

private lemma surviving (a : Option ι → ℝ) (w : Cube ι → ℝ) (hU : 2*(j+1)+10 ≤ U)
    (hm : budget (j+1) ≤ avg w) (ho : avg (outside a w) ≤ err (6*U)) :
    budget j ≤ 2 * avg (inside a w) := by
  have he : avg w = avg (inside a w) + avg (outside a w) := by
    rw [← avg_add]
    exact congrArg avg (funext (decomp a w))
  linarith only [budget_step hU, hm, ho, he]

private lemma coordinate (a : Option ι → ℝ) (w : Cube ι → ℝ) (z : Cube ι)
    (hz : Q.aff a z ≠ 0) (hm : budget j ≤ 2 * avg (inside a w)) :
    ∃ i : ι, a (some i) ≠ 0 := by
  by_contra! h
  have he (x : Cube ι) : Q.aff a x = a none := by simp [aff_lin, lin, h]
  have hn : a none ≠ 0 := by rwa [he] at hz
  have ht : avg (inside a w) = 0 := by simp [inside, avg, he, hn]
  linarith only [hm, ht, budget_pos j]

private lemma folded_wt (a : Option ι → ℝ) (i : ι) (hi : a (some i) ≠ 0)
    (w : Cube ι → ℝ) (hw : wt w) :
    wt (folded i (inside a w)) := by
  intro x
  by_cases hx : Q.aff a x = 0
  · have hb : bit (x i) ≠ 0 := by cases h : x i <;> simp [bit, zi]
    have hn : Q.aff a (toggle i x) ≠ 0 := by
      rw [aff_flip a i x hx]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hi hb)
    simpa [folded, inside, hx, hn] using hw x
  · by_cases hy : Q.aff a (toggle i x) = 0
    · simpa [folded, inside, hx, hy] using hw (toggle i x)
    · simp [folded, inside, hx, hy]

private lemma folded_mass (i : ι) (u : Cube ι → ℝ) :
    avg (folded i u) = 2 * avg u := by
  unfold folded
  rw [avg_add, avg_flip, two_mul]

private lemma folded_ms (i : ι) (T : Cube ι → ℝ) (hT : ms T ≤ (2:ℝ)^(2*U)) :
    ms (folded i T) ≤ (2:ℝ)^(2*(U+1)) := by
  calc
    _ ≤ avg (fun x => 2 * (T x)^2 + 2 * (T (toggle i x))^2) := by
      refine avg_mono fun x => ?_
      unfold folded
      nlinarith only [sq_nonneg (T x - T (toggle i x))]
    _ = 4 * ms T := by
      rw [avg_add, avg_flip i (fun x => 2 * (T x)^2)]
      simp only [ms, avg, ← mul_sum]
      ring
    _ ≤ 4 * (2:ℝ)^(2*U) := by gcongr
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring

private lemma transfer (a : Option ι → ℝ) (i : ι) (p q w T : Cube ι → ℝ)
    (he : ∀ x, Q.aff a x = 0 → q x = p x ∧ q (toggle i x) = p x) :
    avg (fun x => sgn (q x) * folded i (inside a w) x * T x) =
      avg (fun x => sgn (p x) * inside a w x * folded i T x) := by
  simp only [folded, mul_add, add_mul, avg_add]
  rw [← avg_flip i (fun x => sgn (q x) * inside a w (toggle i x) * T x)]
  congr 1
  · apply congrArg avg
    funext x
    by_cases h : Q.aff a x = 0
    · rw [(he x h).1]
    · simp [inside, h]
  · apply congrArg avg
    funext x
    rw [twice]
    by_cases h : Q.aff a x = 0
    · rw [(he x h).2]
    · simp [inside, h]

private lemma lost (a : Option ι → ℝ) (p w T : Cube ι → ℝ) (hw : wt w)
    (hU : 2 ≤ U) (ho : avg (outside a w) ≤ err (6*U))
    (hm : ms T ≤ (2:ℝ)^(2*(U+1))) :
    -err (U+1) ≤ avg (fun x => sgn (p x) * outside a w x * T x) := by
  have hl : avg (fun x => (sgn (p x) * outside a w x)^2) ≤ err (6*U) := by
    refine le_trans (avg_mono fun x => ?_) ho
    have h : 0 ≤ outside a w x ∧ outside a w x ≤ 1 := by
      unfold outside
      split
      · simp
      · exact hw x
    unfold sgn
    split <;> nlinarith only [h.1, h.2]
  have h := (SlabProof.cauchy (fun x => sgn (p x) * outside a w x) T).trans
    ((mul_le_mul hl hm (show 0 ≤ ms T from
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      (by unfold err; positivity)).trans (loss_step hU))
  exact (abs_le.mp (le_trans (sq_le_sq.mp h) (abs_of_pos
    (show 0 < err (U+1) by unfold err; positivity)).le)).1

private lemma restore (a : Option ι → ℝ) (p w T : Cube ι → ℝ) (hw : wt w)
    (hU : 2 ≤ U) (ho : avg (outside a w) ≤ err (6*U))
    (hm : ms T ≤ (2:ℝ)^(2*(U+1)))
    (hc : err U ≤ avg (fun x => sgn (p x) * inside a w x * T x)) :
    err (U+4) ≤ avg (fun x => sgn (p x) * w x * T x) := by
  have he : avg (fun x => sgn (p x) * w x * T x) =
      avg (fun x => sgn (p x) * inside a w x * T x) +
      avg (fun x => sgn (p x) * outside a w x * T x) := by
    rw [← avg_add]
    apply congrArg avg
    funext x
    rw [decomp a w x, mul_add, add_mul]
  refine (err_le (show U+1 ≤ U+4 by omega)).trans ?_
  linarith only [he, hc, lost a p w T hw hU ho hm, err_next U]

end Graph

open Graph in
theorem hyperplane : Hyperplane := by
  intro d j U hU ih ι inst dec p w hp hw hm hd
  unfold Diffuse at hd
  push Not at hd
  obtain ⟨a, z, hz, ho⟩ := hd
  have hs := surviving a w hU hm ho
  obtain ⟨i, hi⟩ := coordinate a w z hz hs
  obtain ⟨q, hq, he⟩ := substitute a i hi hp
  have hmass : budget j ≤ avg (folded i (inside a w)) := by rwa [folded_mass]
  obtain ⟨T, ht, hn, hc⟩ :=
    ih ι q (folded i (inside a w)) hq (folded_wt a i hi w hw) hmass
  have hn' := folded_ms i T hn
  refine ⟨folded i T, Poly.add ht (toggle_poly i ht),
    hn'.trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
  rw [transfer a i p q w T he] at hc
  exact restore a p w (folded i T) hw (by omega) ho hn' hc

#print axioms hyperplane

end
end Chow.Deg
