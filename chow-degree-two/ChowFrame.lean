import ChowGrid
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract a short real frame from the grid and the integer counting lemma. -/

namespace Chow
noncomputable section
open Finset

namespace FrameAux
variable {d : ℕ}

private def box (p n : ℕ) (a : Vec d) : Vec d :=
  fun j => a j * n / (p : ℤ)

private def unitRow (j : Fin d) : Vec d := fun k => if j = k then 1 else 0

/-- Include the differences within every box, together with the origin and basis. -/
private def rows (p n : ℕ) (F : Finset (Vec d)) : Finset (Vec d) :=
  insert 0 ((univ.image unitRow) ∪
    F.biUnion (fun b => (F.filter fun a => box p n a = box p n b).image (fun a => a - b)))

private lemma rows_span (p n : ℕ) (F : Finset (Vec d)) : spans (rows p n F) := by
  intro v hv
  funext j
  have hj : unitRow j ∈ rows p n F :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem unitRow (mem_univ j)))
  simpa [eval, unitRow, ite_mul] using hv _ hj

private lemma box_range (x p n : ℤ) (hp : 0 < p) (hn : 0 < n) (hx : 0 ≤ x ∧ x < p) :
    x * n / p ∈ Ico 0 n := by
  refine mem_Ico.mpr ⟨Int.ediv_nonneg (mul_nonneg hx.1 hn.le) hp.le, ?_⟩
  apply lt_of_mul_lt_mul_right _ hp.le
  exact (Int.ediv_mul_le _ hp.ne').trans_lt ((mul_lt_mul_of_pos_right hx.2 hn).trans_eq
    (mul_comm p n))

private lemma same_box (x y p n : ℤ) (hp : 0 < p) (hn : 0 ≤ n)
    (he : x * n / p = y * n / p) : |(x : ℝ) - (y : ℝ)| * (n : ℝ) ≤ (p : ℝ) := by
  have hsub : (x - y) * n = x * n % p - y * n % p := by
    have h₁ := Int.emod_add_mul_ediv (x * n) p
    have h₂ := Int.emod_add_mul_ediv (y * n) p
    rw [he] at h₁
    rw [sub_mul]
    omega
  have h : |(x - y) * n| ≤ p := by
    rw [hsub, abs_le]
    have h₁ := Int.emod_nonneg (x * n) hp.ne'
    have h₂ := Int.emod_nonneg (y * n) hp.ne'
    have h₃ := Int.emod_lt_of_pos (x * n) hp
    have h₄ := Int.emod_lt_of_pos (y * n) hp
    omega
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn), ← abs_mul]
  exact_mod_cast h

/-- Subtracting a representative embeds each nonempty fiber into the same row set. -/
private lemma rows_cover (p n : ℕ) (F : Finset (Vec d)) (hp : 0 < p) (hn : 0 < n)
    (hF : ∀ a ∈ F, ∀ j, 0 ≤ a j ∧ a j < (p : ℤ)) :
    F.card ≤ n ^ d * (rows p n F).card := by
  let boxes : Finset (Vec d) := Fintype.piFinset (fun _ : Fin d => Ico (0 : ℤ) (n : ℤ))
  have hm : Set.MapsTo (box p n) (F : Set (Vec d)) (boxes : Set (Vec d)) := by
    intro a ha
    exact Fintype.mem_piFinset.mpr fun j =>
      box_range _ _ _ (by exact_mod_cast hp) (by exact_mod_cast hn) (hF a ha j)
  have hc : boxes.card = n ^ d := by
    simp [boxes, Int.card_Ico]
  calc
    F.card = ∑ z ∈ boxes, (F.filter fun a => box p n a = z).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _z ∈ boxes, (rows p n F).card := by
      refine sum_le_sum fun z _ => ?_
      rcases (F.filter fun a => box p n a = z).eq_empty_or_nonempty with h | ⟨b, hb⟩
      · simp [h]
      obtain ⟨hbF, hbz⟩ := mem_filter.mp hb
      apply card_le_card_of_injOn (fun a => a - b)
      · intro a ha
        obtain ⟨haF, haz⟩ := mem_filter.mp ha
        exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
          ⟨b, hbF, mem_image_of_mem _ (mem_filter.mpr ⟨haF, haz.trans hbz.symm⟩)⟩))
      · intro a _ a' _ he
        simpa using he
    _ = n ^ d * (rows p n F).card := by rw [sum_const, smul_eq_mul, hc]

private def scale (p : ℕ) (z : Vec d) : Row d := fun j => (z j : ℝ) / (p : ℝ)

variable {ι : Type} [Fintype ι]

private lemma unit_energy (B : Matrix ι (Fin d) ℤ) (L p : ℕ) (j : Fin d)
    (hs : small B L) (hp : 0 < (p : ℝ)) (hp₂ : (p : ℝ)^2 = (2 : ℝ)^(20*L)) :
    energy (liftW B (scale p (unitRow j))) ≤ 1 := by
  have he (i : ι) : liftW B (scale p (unitRow j)) i = (B i j : ℝ) / (p : ℝ) := by
    simp [liftW, scale, unitRow, mul_ite, div_eq_mul_inv]
  unfold energy
  simp_rw [he, div_pow, div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_one (pow_pos hp _), hp₂]
  exact hs.2 j

private lemma rows_energy (B : Matrix ι (Fin d) ℤ) (L p : ℕ) (F : Finset (Vec d))
    (hL : 1000 ≤ L) (hs : small B L) (hp : 0 < p)
    (hp₂ : (p : ℝ)^2 = (2 : ℝ)^(20*L))
    (hgrid : ∀ a ∈ F, ∀ b ∈ F,
      (∀ j, |(a j:ℝ) - (b j:ℝ)| * (10 * (L:ℝ)) ≤ (p:ℝ)) →
      energy (liftW B (fun j => ((a j:ℝ) - (b j:ℝ)) / (p:ℝ))) ≤ (L:ℝ)^10)
    (z : Vec d) (hz : z ∈ rows p (10*L) F) :
    energy (liftW B (scale p z)) ≤ (L : ℝ)^10 := by
  rcases mem_insert.mp hz with rfl | hz
  · simp [energy, liftW, scale]
  rcases mem_union.mp hz with hj | hb
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hj
    have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    exact (unit_energy B L p j hs (by exact_mod_cast hp) hp₂).trans (one_le_pow₀ hL₁)
  obtain ⟨b, hbF, h⟩ := mem_biUnion.mp hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  obtain ⟨haF, hab⟩ := mem_filter.mp ha
  have hclose (j : Fin d) : |(a j:ℝ) - (b j:ℝ)| * (10 * (L:ℝ)) ≤ (p:ℝ) := by
    have h := same_box (a j) (b j) (p : ℤ) ((10*L : ℕ) : ℤ)
      (by exact_mod_cast hp) (by positivity) (congrFun hab j)
    simpa using h
  unfold scale
  simp only [Pi.sub_apply, Int.cast_sub]
  exact hgrid a haF b hbF hclose

private lemma absorb (L d : ℕ) (hL : 1000 ≤ L) (hd : d ≤ L) :
    2 * (30 * (L : ℝ)) ^ d ≤ (L : ℝ) ^ (10*L) := by
  have hl : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1 : ℝ) ≤ L := by linarith
  calc
    2 * (30 * (L : ℝ)) ^ d ≤ (L : ℝ) * ((L : ℝ)^2)^d := by
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ = (L : ℝ) ^ (2*d+1) := by rw [pow_succ _ (2*d), pow_mul, mul_comm]
    _ ≤ (L : ℝ) ^ (10*L) := pow_le_pow_right₀ h₁ (by omega)

private lemma cardinal_bound (L d : ℕ) (hL : 1000 ≤ L) (hd : d ≤ L)
    (F S : Finset (Vec d)) (hS : 0 ∈ S) (H : Matrix (Fin d) (Fin d) ℤ)
    (hcover : F.card ≤ (10*L)^d * S.card) (hcount : (S.card : ℝ) ≤ 3^d * |detR H|) :
    (F.card : ℝ) + 1 ≤ (L : ℝ) ^ (10*L) * |detR H| := by
  have hF : (F.card : ℝ) ≤ (10 * (L : ℝ))^d * (S.card : ℝ) := by exact_mod_cast hcover
  have h₁ : (1 : ℝ) ≤ (10 * (L : ℝ))^d * (S.card : ℝ) := by
    have hpos : 0 < (10*L)^d * S.card :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (card_pos.mpr ⟨0, hS⟩)
    exact_mod_cast (show 1 ≤ (10*L)^d * S.card from hpos)
  calc
    (F.card : ℝ) + 1 ≤ 2 * ((10 * (L : ℝ))^d * (S.card : ℝ)) := by
      rw [two_mul]
      exact add_le_add hF h₁
    _ ≤ 2 * ((10 * (L : ℝ))^d * (3^d * |detR H|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount (by positivity)) (by norm_num)
    _ = 2 * (30 * (L : ℝ))^d * |detR H| := by
      rw [← mul_assoc ((10 * (L : ℝ))^d), ← mul_pow,
          show 10 * (L : ℝ) * 3 = 30 * (L : ℝ) by ring, mul_assoc]
    _ ≤ (L : ℝ)^(10*L) * |detR H| :=
      mul_le_mul_of_nonneg_right (absorb L d hL hd) (abs_nonneg _)

end FrameAux

open FrameAux

/-- Counting within boxes turns the grid estimate into a real frame bound. -/
theorem frame : Counting → Grid → Frame := by
  intro count grid ι _ _ L d B hL hd hs
  let p := modulus L
  have hp : 0 < p := Nat.pow_pos (by decide : 0 < 2)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp₂ : (p : ℝ)^2 = (2 : ℝ)^(20*L) := by
    unfold p modulus
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show 10 * L * 2 = 20 * L by omega]
  obtain ⟨F, hF, hgrid, hprob⟩ := grid ι L d B hL hd hs
  let S := rows p (10*L) F
  obtain ⟨H, hH, hne, hcount⟩ := count d S (rows_span p (10*L) F)
  let V : Matrix (Fin d) (Fin d) ℝ := (p : ℝ)⁻¹ • (H.map fun z => (z : ℝ))
  have hdet : V.det = detR H / (p : ℝ)^d := by
    unfold V detR
    rw [Matrix.det_smul, Fintype.card_fin, Int.cast_det, inv_pow, div_eq_mul_inv, mul_comm]
  refine ⟨V, hdet.symm ▸ div_ne_zero hne (pow_ne_zero d hpR.ne'), ?_, ?_⟩
  · intro j
    have hj : V j = scale p (H j) := by
      funext k
      change (p : ℝ)⁻¹ * (H j k : ℝ) = (H j k : ℝ) / (p : ℝ)
      rw [div_eq_mul_inv, mul_comm]
    rw [hj]
    exact rows_energy B L p F hL hs hp hp₂ hgrid _ (hH j)
  · intro y
    have hcover := rows_cover p (10*L) F hp (by omega) hF
    have hnum := cardinal_bound L d hL hd F S (mem_insert_self _ _) H hcover hcount
    rw [hdet, abs_div, abs_of_pos (pow_pos hpR d), ← mul_div_assoc]
    exact (hprob y).trans (div_le_div_of_nonneg_right hnum (pow_pos hpR d).le)

#print axioms frame
end
end Chow
