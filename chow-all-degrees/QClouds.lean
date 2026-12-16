import QCloudGrid
import QCloudFill
import ChowFourier
import ChowCompression
import SharpProjection
import SharpCofactorTarget

/-!
Select central sign rows annihilating the given score. The atom estimate
forces the set of these rows and a short integer frequency set to have
large product of cardinalities. Thickening the frequencies preserves the
density and gives the required large scale.
-/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Cloud
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d L : ℕ}

private lemma central_rows (B : Matrix ι (Fin d) ℤ) (v : Row d)
    (hL : 1000 ≤ L) (hd : d ≤ L) (hb : basisRows B)
    (hm : err L / 2 ≤ prob (fun x => eval (view B x) v = 0)) :
    ∃ E : Finset (Vec d), E.Nonempty ∧ v ∈ ann E ∧
      (∀ y ∈ E, Sharp.central B L y) ∧ err L / 4 ≤ prob (fun x => view B x ∈ E) := by
  let E := (univ.image (view B)).filter fun y => eval y v = 0 ∧ Sharp.central B L y
  let bad (x : Cube ι) := ∃ w : Row d, 1024 * (L:ℝ) * energy (liftW B w) <
    (eval (view B x) w)^2
  have hbad : prob bad ≤ err L / 4 := Sharp.small_projection ι L d B hL hd hb
  have hgood : err L / 4 ≤ prob (fun x => view B x ∈ E) := by
    have hu := prob_except (fun x => eval (view B x) v = 0) (fun x => view B x ∈ E) bad
      (fun x hx he => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), he,
        fun w => le_of_not_gt fun h => hx ⟨w,h⟩⟩)
    linarith only [hm, hu, hbad]
  refine ⟨E, ?_, fun y hy => (mem_filter.mp hy).2.1, fun y hy => (mem_filter.mp hy).2.2, hgood⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he] at hgood
  have hp : 0 < err L / 4 := by unfold err; positivity
  apply hp.not_ge
  simpa [prob, avg] using hgood

private lemma view_bound (B : Matrix ι (Fin d) ℤ) (E : Finset (Vec d)) (k : ℝ)
    (h : ∀ y, prob (fun x => view B x = y) ≤ k) :
    prob (fun x => view B x ∈ E) ≤ (E.card:ℝ) * k := by
  calc
    _ = ∑ y ∈ E, prob (fun x => view B x = y) := by
      unfold prob avg
      rw [← sum_div, sum_comm]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : view B x ∈ E
      · rw [sum_eq_single_of_mem (view B x) hx]
        · simp [hx]
        · intro y _ hne
          simp [hne.symm]
      · simp only [if_neg hx]
        symm
        apply sum_eq_zero
        intro y hy
        have hne : view B x ≠ y := fun he => hx (he.symm ▸ hy)
        simp [hne]
    _ ≤ ∑ _y ∈ E, k := sum_le_sum fun y _ => h y
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private lemma cost (hL : 1000 ≤ L) (hd : d ≤ L) :
    ((2:ℝ)^L * 4) * (2 * (10 * (L:ℝ))^d) ≤ (L:ℝ)^(20*L) := by
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (1:ℝ) ≤ L := by linarith
  calc
    _ ≤ ((L:ℝ)^L * L) * (L * ((L:ℝ)^2)^d) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by linarith)
          (by norm_num) (by positivity)
      · exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
          (by positivity) (by positivity)
    _ = (L:ℝ)^(L+1+(2*d+1)) := by
      rw [pow_add _ (L+1), pow_succ _ L, pow_succ' _ (2*d), pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hl' (by omega)

private lemma product_bound (hL : 1000 ≤ L) (hd : d ≤ L)
    (e h p M : ℝ) (he : 0 ≤ e) (hh : 0 ≤ h) (hp : 0 < p) (hM : 0 ≤ M)
    (hm : err L / 4 ≤ e * (2 * (10 * (L:ℝ))^d * h / p^d)) :
    (p*M)^d ≤ (L:ℝ)^(20*L) * e * (h * M^d) := by
  rw [err, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at hm
  rw [mul_pow, ← mul_assoc _ h]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hM d)
  calc
    _ ≤ e * (2 * (10 * (L:ℝ))^d * h) * (2^L * 4) := hm
    _ = ((2:ℝ)^L * 4) * (2 * (10 * (L:ℝ))^d) * e * h := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost hL hd) he) hh

omit [DecidableEq ι] in
private lemma central_bound {B : Matrix ι (Fin d) ℤ} {y x : Vec d} {N : ℝ}
    (hL : 1000 ≤ L) (hn : 0 ≤ N) (hy : Sharp.central B L y)
    (hx : sqLift B x ≤ 4 * N^2 * (L:ℝ)^10) :
    |eval y (realVec x)| ≤ N * (L:ℝ)^15 := by
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (1:ℝ) ≤ L := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ 1024 * (L:ℝ) * (4 * N^2 * (L:ℝ)^10) :=
      (hy (realVec x)).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    _ = N^2 * (4096 * (L:ℝ)^11) := by ring
    _ ≤ N^2 * ((L:ℝ)^2 * (L:ℝ)^11) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← pow_add, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide)) (sq_nonneg _)

omit [DecidableEq ι] in
private lemma difference_bound {B : Matrix ι (Fin d) ℤ} {x z : Vec d} {N : ℝ}
    (hL : 1000 ≤ L) (hx : sqLift B x ≤ 4 * N^2 * (L:ℝ)^10)
    (hz : sqLift B z ≤ 4 * N^2 * (L:ℝ)^10) :
    sqLift B (x-z) ≤ (N * (L:ℝ)^10)^2 := by
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (1:ℝ) ≤ L := by linarith
  apply (sub_energy B x z).trans
  calc
    _ ≤ N^2 * (16 * (L:ℝ)^10) := by linarith only [hx,hz]
    _ ≤ N^2 * ((L:ℝ) * (L:ℝ)^10) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← pow_succ', mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide)) (sq_nonneg _)

end Cloud

open Cloud in
theorem clouds : Clouds := by
  intro ι _ _ d L B v hL hd hs hb hm
  let p := modulus L
  let M := L^(100*L)
  have hp₁ : (1:ℝ) ≤ p := by
    unfold p modulus
    exact_mod_cast (show 1 ≤ 2^(10*L) from Nat.pow_pos (by decide))
  have hp : (0:ℝ) < p := zero_lt_one.trans_le hp₁
  have hp₂ : (p:ℝ)^2 = (2:ℝ)^(20*L) := by
    unfold p modulus
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show 10*L*2 = 20*L by omega]
  have hM : 2 ≤ M := by
    exact (show 2 ≤ L by omega).trans
      ((pow_one L).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨E, hE, hv, hc, hgood⟩ := central_rows B v hL hd hb hm
  obtain ⟨H, hz, hu, hatom⟩ := grid_cloud grid B L hL hd hs
  obtain ⟨F, hF, hspan, hcard, henergy⟩ := fill_cloud B p L M hL hd hM
    (by intro j; rw [hp₂]; exact hs.2 j) H hz hu
  refine ⟨E, F, (p:ℝ) * M, hE, hF, hspan, hv, ?_, ?_, ?_, ?_⟩
  · have hm' : (M:ℝ) = (L:ℝ)^(100*L) := by simp [M]
    rw [← hm']
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hp₁
  · rw [hcard, Nat.cast_mul, Nat.cast_pow M d]
    exact product_bound hL hd _ _ _ M (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp
      (Nat.cast_nonneg M) (hgood.trans (view_bound B E _ hatom))
  · intro y hy x hx
    exact central_bound hL (by positivity) (hc y hy) (henergy x hx)
  · intro x hx z hz'
    exact difference_bound hL (henergy x hx) (henergy z hz')

#print axioms Chow.Q.clouds
end
end Chow.Q
