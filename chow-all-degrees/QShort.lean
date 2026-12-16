import QShortTarget
import ChowMain
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Retain the ternary matrix during clipping, then use a large fiber
of the dual pairing to construct short integral directions. -/

namespace Chow.Q
noncomputable section
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d L : ℕ}

private lemma lin_ext (a b : ι → ℝ) (h : ∀ x, lin a x = lin b x) : ∀ i, a i = b i := by
  let c : ι → ℝ := fun i => a i - b i
  have hzero (x) : lin c x = 0 := by
    simp only [c, lin, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (h x)
  have hs := AntiProof.second c
  simp only [hzero, zero_mul, sum_const_zero] at hs
  have he : energy c = 0 := (mul_eq_zero.mp hs.symm).resolve_left (by positivity)
  intro i
  have hi : (c i)^2 ≤ energy c :=
    single_le_sum (f := fun j => (c j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [he] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

omit [DecidableEq ι] in
private lemma residual_bound (r w : ι → ℝ) (hL : 1000 ≤ L)
    (hr : energy r ≤ (2 : ℝ)^(20*L)) (hw : energy w ≤ (L : ℝ)^(150*L)) :
    energy (fun i => r i + w i) ≤ (L : ℝ)^(1000*L) := by
  have h4 : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have h2 : (2 : ℝ) ≤ L := by linarith
  have h1 : (1 : ℝ) ≤ L := by linarith
  have hr' : energy r ≤ (L : ℝ)^(150*L) :=
    hr.trans ((pow_le_pow_left₀ (by norm_num) h2 _).trans (pow_le_pow_right₀ h1 (by omega)))
  calc
    _ ≤ ∑ i, (2 * (r i)^2 + 2 * (w i)^2) :=
      sum_le_sum fun i _ => by nlinarith only [sq_nonneg (r i - w i)]
    _ = 2 * energy r + 2 * energy w := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ 4 * (L : ℝ)^(150*L) := by linarith only [hr', hw]
    _ ≤ (L : ℝ)^(150*L + 1) := by rw [pow_succ']; gcongr
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

/-- In the compression proof both scores use the same residual and matrix.
Consequently their difference is an exact lift with a large zero fiber. -/
private theorem decompose (a : ι → ℝ) (hL : 1000 ≤ L)
    (hp : err L ≤ prob (fun x => |lin a x| ≤ 1)) :
    ∃ (d : ℕ) (B : Matrix ι (Fin d) ℤ) (w : Row d) (b : ι → ℝ),
      d ≤ L ∧ small B L ∧ basisRows B ∧
      err L / 2 ≤ prob (fun x => eval (view B x) w = 0) ∧
      energy b ≤ (L : ℝ)^(1000*L) ∧ ∀ i, a i = b i + liftW B w i := by
  obtain ⟨d, B, v, r, hd, hB, hsmall, hr, hdecomp⟩ :=
    reduction ι a L hL hp (anti ι a L hL hp)
  obtain ⟨V, _, he, hpV⟩ := frame counting grid ι L d B hL hd hsmall
  obtain ⟨S, bad, hS, hVS, _, hlow, hgood⟩ := typical tail ι L d B V r hL hd hB hr he
  let K := (2 : ℝ)^(20*L)
  obtain ⟨u, A, hA, hAS, hnear, htight, hclip⟩ := clip d S v K hS (by unfold K; positivity)
  obtain ⟨H, hHA, _, hsize⟩ := counting d A hA
  have active (x) (hx : ¬bad x) (ha : |lin a x| ≤ 1) :
      view B x ∈ A ∧ eval (view B x) (v - u) = 0 := by
    obtain ⟨hs, hr'⟩ := hgood x hx
    have hbound : |eval (view B x) v| ≤ K := by
      rw [hdecomp x] at ha
      obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
      unfold K
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (lin r x), neg_le_abs (lin r x)]
    refine ⟨hnear _ hs hbound, ?_⟩
    simp only [eval, Pi.sub_apply, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr ((hclip _ hs).1 hbound).symm
  have hm : err L / 2 ≤ prob (fun x => view B x ∈ A) := by
    have h := prob_except (fun x => |lin a x| ≤ 1) (fun x => view B x ∈ A) bad
      (fun x hx ha => (active x hx ha).1)
    linarith only [hp, h, hlow]
  have hz : err L / 2 ≤ prob (fun x => eval (view B x) (v - u) = 0) := by
    have h := prob_except (fun x => |lin a x| ≤ 1)
      (fun x => eval (view B x) (v - u) = 0) bad (fun x hx ha => (active x hx ha).2)
    linarith only [hp, h, hlow]
  have hdet := determinants ι L d B A H V hL hd hpV hsize hm
  have hwn := cramer ι L d B H V u hL hd he (fun i => hVS _ (hAS (hHA i)))
    (fun i => htight _ (hHA i)) hdet
  refine ⟨d, B, v-u, fun i => r i + liftW B u i, hd, hsmall, hB, hz,
    residual_bound _ _ hL hr hwn, ?_⟩
  have hc : ∀ i, a i = r i + liftW B v i := by
    apply lin_ext a (fun i => r i + liftW B v i)
    intro x
    rw [hdecomp, ← lin_liftW]
    simp only [lin, add_mul, sum_add_distrib]
  intro i
  rw [hc]
  simp only [liftW, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

variable {m : ℕ} {N e f g : ℝ}

/-- Cancel the codimension powers of the grid scale in the dual bound. -/
private lemma fiber_size (hL : (1000 : ℝ) ≤ L) (hd : d ≤ L) (hm : m ≤ d)
    (hN : 0 < N) (hg : 0 ≤ g)
    (hcloud : N^d ≤ (L : ℝ)^(20*L) * e * f)
    (hdual : f * e ≤ g * (10 * ((d : ℝ)+1) * (N * (L : ℝ)^15))^(d-m)) :
    N^m ≤ (L : ℝ)^(40*L) * g := by
  have hl : (1 : ℝ) ≤ L := by linarith
  have hdim : (d : ℝ) ≤ L := by exact_mod_cast hd
  have hfactor : 10 * ((d : ℝ)+1) * (N * (L : ℝ)^15) ≤ (L : ℝ)^17 * N := by
    calc
      _ ≤ (L : ℝ)^2 * (N * (L : ℝ)^15) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos hN (d-m))
  calc
    N^m * N^(d-m) = N^d := by rw [← pow_add, Nat.add_sub_of_le hm]
    _ ≤ (L : ℝ)^(20*L) * (f * e) := by rw [mul_comm f, ← mul_assoc]; exact hcloud
    _ ≤ (L : ℝ)^(20*L) * (g * ((L : ℝ)^17 * N)^(d-m)) := by
      refine mul_le_mul_of_nonneg_left (hdual.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfactor _) hg
    _ = (L : ℝ)^(20*L + 17*(d-m)) * g * N^(d-m) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by omega)) hg) (by positivity)

private lemma radius_factor {c : ℝ} (hL : (1000 : ℝ) ≤ L) (hN : 0 < N)
    (hc : c ≤ 4) : c * (N * (L : ℝ)^10) ≤ (L : ℝ)^11 * N := by
  calc
    _ ≤ (L : ℝ) * (N * (L : ℝ)^10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

private lemma enough_points (hL : 1000 ≤ L) (hm : m ≤ L) (hN : (L : ℝ)^(100*L) ≤ N)
    (hf : N^m ≤ (L : ℝ)^(40*L) * g) (hm0 : 0 < m) :
    (2 * (N * (L : ℝ)^10))^(m-1) < g := by
  have hl : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hl' : (1 : ℝ) < L := by linarith
  have hp : 0 < N := (pow_pos (zero_lt_one.trans hl') _).trans_le hN
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (L : ℝ)^(40*L) by positivity)
  calc
    _ ≤ (L : ℝ)^(40*L) * ((L : ℝ)^11 * N)^(m-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (radius_factor hl hp (by norm_num)) _) (by positivity)
    _ = (L : ℝ)^(40*L + 11*(m-1)) * N^(m-1) := by
      rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
    _ < N * N^(m-1) := mul_lt_mul_of_pos_right
      ((pow_lt_pow_right₀ hl' (show 40*L + 11*(m-1) < 100*L by omega)).trans_le hN)
      (by positivity)
    _ = N^m := by rw [← pow_succ', Nat.sub_add_cancel hm0]
    _ ≤ _ := hf

private lemma lengths_bound {P : ℝ} (hL : 1000 ≤ L) (hm : m ≤ L) (hN : 0 < N)
    (hg : 0 < g) (hf : N^m ≤ (L : ℝ)^(40*L) * g)
    (hpack : g^2 * P ≤ (4 * (N * (L : ℝ)^10))^(2*m)) :
    P ≤ (L : ℝ)^(1000*L) := by
  have hl : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  calc
    _ ≤ ((L : ℝ)^11 * N)^(2*m) := hpack.trans
      (pow_le_pow_left₀ (by positivity) (radius_factor hl hN le_rfl) _)
    _ = (L : ℝ)^(11*(2*m)) * (N^m)^2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul N, Nat.mul_comm m 2]
    _ ≤ (L : ℝ)^(11*(2*m)) * ((L : ℝ)^(40*L) * g)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2) (by positivity)
    _ = g^2 * (L : ℝ)^(11*(2*m) + 40*L*2) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
      (sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
private lemma lift_sum {s : ℕ} (B : Matrix ι (Fin d) ℤ) (w : Row d)
    (k : Fin s → Vec d) (t : Fin s → ℝ) (ht : ∀ i, w i = ∑ j, t j * (k j i : ℝ))
    (i : ι) : liftW B w i = ∑ j, t j * (intLift B (k j) i : ℝ) := by
  simp only [liftW, ht, intLift, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem short : Clouds → Dual → Pack → Short := by
  intro clouds dual pack ι _ _ a L hL hp
  obtain ⟨d, B, w, b, hd, hsmall, hbasis, hz, hb, ha⟩ := decompose a hL hp
  obtain ⟨E, F, N, he, hf, hspan, hw, hN, hcloud, hpair, hdist⟩ :=
    clouds ι d L B w hL hd hsmall hbasis hz
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl₀ : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hN₁ : 1 ≤ N := (one_le_pow₀ hl).trans hN
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  obtain ⟨G, hg, hGF, hann, hdual⟩ :=
    dual d E F (N * (L : ℝ)^15) (one_le_mul_of_one_le_of_one_le hN₁ (one_le_pow₀ hl))
      hf he hspan hpair
  have hm : Module.finrank ℝ (ann E) ≤ d := by
    simpa [Row] using (ann E).finrank_le
  have hg₀ : 0 < (G.card : ℝ) := by exact_mod_cast card_pos.mpr hg
  have hsize := fiber_size hl₀ hd hm hN₀ hg₀.le hcloud hdual
  obtain ⟨s, k, hs, hprod, hgen⟩ := pack ι d B E G (N * (L : ℝ)^10) hbasis
    (one_le_mul_of_one_le_of_one_le hN₁ (one_le_pow₀ hl)) hg hann
    (fun x hx z hz => hdist x (hGF hx) z (hGF hz))
    (enough_points hL (hm.trans hd) hN hsize)
  obtain ⟨t, ht⟩ := hgen w hw
  refine ⟨s, fun j => intLift B (k j), t, b, hs.trans hd,
    lengths_bound hL (hm.trans hd) hN₀ hg₀ hsize hprod, hb, ?_⟩
  intro i
  rw [ha i, lift_sum B w k t ht i]

#print axioms short

end
end Chow.Q
