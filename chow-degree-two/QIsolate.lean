import QIsolRows
import ChowAffine

/-! Isolating one point from the full zero set of an affine form.
This implements "Integer interpolation on the head" from
`../chow-hierarchy/simultaneous.tex` with one sufficiently large
finite rescaling and the residual-tolerant integer separator. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Matrix Classical

namespace IsolProof

variable {ι : Type} {L s : ℕ}

private theorem abs_coord (z : Cube ι) (i : Option ι) : |coord z i| = 1 := by
  cases i with
  | none => simp [coord]
  | some i => cases h : z i <;> simp [coord, bit, zi, h]

private theorem cast_icoord (z : Cube ι) (i : Option ι) :
    (icoord z i:ℝ) = coord z i := by
  cases i <;> simp [icoord, coord, bit]

variable [Fintype ι]

private theorem iaff_le (k : Option ι → ℤ) (z : Cube ι) :
    |(iaff k z:ℝ)| ≤ vecSize k := by
  rw [iaff, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [Int.cast_mul, cast_icoord, abs_mul, abs_coord, mul_one]
  exact le_add_of_nonneg_left zero_le_one

private theorem lin_scaled (a : Option ι → ℝ) (t : ℝ) (y : Cube (Option ι)) :
    lin (fun i => t * a i) y = t * bit (y none) * aff a (Affine.project y) := by
  rw [lin, aff, mul_sum]
  apply sum_congr rfl
  intro i _
  cases i with
  | none => simp [coord]; ring
  | some i =>
    change _ = _ * (a (some i) * bit (Affine.project y i))
    rw [Affine.bit_project]
    cases h : y none <;> simp [bit, zi]

private theorem prob_scaled [DecidableEq ι] (a : Option ι → ℝ) (t : ℝ) :
    prob (fun z => aff a z = 0) ≤ prob (fun y => |lin (fun i => t * a i) y| ≤ 1) := by
  unfold prob
  rw [← Affine.avg_project (fun z => if aff a z = 0 then (1:ℝ) else 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y _
  split
  next h => simp [lin_scaled, h]
  next => split <;> norm_num

private theorem residual (r : Option ι → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hr : energy r ≤ B) (z : Cube ι) :
    |aff r z| ≤ (Fintype.card (Option ι):ℝ) * B := by
  unfold aff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Option ι, B := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_coord, mul_one]
      have h : (r i)^2 ≤ energy r :=
        single_le_sum (f := fun j => (r j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact abs_le.mpr (by constructor <;> nlinarith only [h.trans hr, hB])
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private theorem decomp (a r : Option ι → ℝ) (t : ℝ)
    (k : Fin s → Option ι → ℤ) (v : Row s)
    (hd : ∀ i, t * a i = r i + ∑ j, v j * (k j i:ℝ)) (z : Cube ι) :
    t * aff a z = aff r z + ∑ j, (iaff (k j) z:ℝ) * v j := by
  simp only [aff, iaff, Int.cast_sum, Int.cast_mul, cast_icoord]
  rw [mul_sum]
  simp only [← mul_assoc, hd, add_mul, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

private theorem combination (k : Fin s → Option ι → ℤ) (c : Vec s) (z : Cube ι) :
    iaff (fun i => ∑ j, c j * k j i) z = c ⬝ᵥ (fun j => iaff (k j) z) := by
  simp only [iaff, dotProduct, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem size_one (k : Option ι → ℤ) : 1 ≤ vecSize k :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

private theorem size_le_prod (k : Fin s → Option ι → ℤ) (j : Fin s) :
    vecSize (k j) ≤ ∏ i, vecSize (k i) := by
  calc
    _ = ∏ i, if i = j then vecSize (k j) else 1 := by simp
    _ ≤ _ := by
      apply prod_le_prod
      · intro i _
        split
        · exact zero_le_one.trans (size_one _)
        · exact zero_le_one
      · intro i _
        split
        next h => rw [h]
        next => exact size_one _

private theorem size_combination (k : Fin s → Option ι → ℤ) (c : Vec s) (B : ℝ)
    (hs : (s:ℝ) ≤ B) (hp : (∏ j, vecSize (k j)) ≤ B)
    (hc : ∀ j, |(c j:ℝ)| ≤ B * B) :
    vecSize (fun i => ∑ j, c j * k j i) ≤ 1 + B^4 := by
  have hB : 0 ≤ B := le_trans (Nat.cast_nonneg _) hs
  unfold vecSize
  apply add_le_add_right
  calc
    _ ≤ ∑ i, ∑ j, |(c j:ℝ)| * |(k j i:ℝ)| := by
      refine sum_le_sum fun i _ => ?_
      rw [Int.cast_sum]
      simpa only [Int.cast_mul, abs_mul] using
        abs_sum_le_sum_abs (fun j => ((c j * k j i:ℤ):ℝ)) univ
    _ = ∑ j, |(c j:ℝ)| * ∑ i, |(k j i:ℝ)| := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _j : Fin s, B * B * B := by
      refine sum_le_sum fun j _ => mul_le_mul (hc j) ?_ (by positivity) (by positivity)
      exact (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one)).trans
        ((size_le_prod k j).trans hp)
    _ = (s:ℝ) * (B * B * B) := by simp
    _ ≤ B * (B * B * B) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

private theorem factorial_bound (hL : 1000 ≤ L) (hs : s ≤ L) :
    (s.factorial : ℝ) ≤ (L:ℝ)^(1000*L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  calc
    _ ≤ (s:ℝ)^s := by exact_mod_cast Nat.factorial_le_pow s
    _ ≤ (L:ℝ)^s := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

private theorem budget (hL : 1000 ≤ L) :
    1 + ((L:ℝ)^(1000*L))^4 ≤ (L:ℝ)^(10000*L) := by
  have h2 : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have h1 : (1:ℝ) ≤ L := by linarith
  rw [← pow_mul]
  calc
    _ ≤ 2 * (L:ℝ)^(1000*L*4) := by
      linarith only [one_le_pow₀ h1 (n := 1000*L*4)]
    _ ≤ (L:ℝ)^(1000*L*4+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

end IsolProof

open IsolProof in
theorem isolate : Short → Isolate := by
  intro short ι _ _ L a x hL hx hp
  let B := (L:ℝ)^(1000*L)
  let R := (Fintype.card (Option ι):ℝ) * B
  let t := (B * (B * B) * R + R + 1) / aff a x
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hLB : (L:ℝ) ≤ B := by
    exact le_self_pow₀ h1 (show 1000*L ≠ 0 by omega)
  have hB := h1.trans hLB
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨s, k, v, r, hs, hk, hr, hd⟩ :=
    short (Option ι) (fun i => t * a i) L hL (hp.trans (prob_scaled a t))
  have hsB : (s:ℝ) ≤ B := (show (s:ℝ) ≤ L by exact_mod_cast hs).trans hLB
  let u (z : Cube ι) : Vec s := fun j => iaff (k j) z
  let E := (univ.filter fun z => aff a z = 0).image u
  let b : Row s := fun j => vecSize (k j)
  have hdet : ((Fintype.card (Fin s)).factorial:ℝ) * (∏ j, b j) ≤ B * B := by
    rw [Fintype.card_fin]
    exact mul_le_mul (factorial_bound hL hs) hk
      (prod_nonneg fun j _ => zero_le_one.trans (size_one _)) hb
  have hE (y) (hy : y ∈ E) : ∃ z, aff a z = 0 ∧ u z = y := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact ⟨z, (mem_filter.mp hz).2, rfl⟩
  have he (y) (hy : y ∈ E) : |∑ j, (y j:ℝ) * v j| ≤ R := by
    obtain ⟨z, hz, rfl⟩ := hE y hy
    have hh := decomp a r t k v hd z
    rw [hz, mul_zero] at hh
    have hneg : ∑ j, (u z j:ℝ) * v j = -aff r z := eq_neg_of_add_eq_zero_right hh.symm
    rw [hneg, abs_neg]
    exact residual r B hB hr z
  have ht : (Fintype.card (Fin s):ℝ) * ((Fintype.card (Fin s)).factorial *
      ∏ j, b j) * R < |∑ j, (u x j:ℝ) * v j| := by
    have hx' : B * (B * B) * R + R + 1 =
        aff r x + ∑ j, (u x j:ℝ) * v j := by
      rw [← div_mul_cancel₀ (B * (B * B) * R + R + 1) hx]
      exact decomp a r t k v hd x
    have hrx : |aff r x| ≤ R := residual r B hB hr x
    apply lt_of_le_of_lt (b := B * (B * B) * R)
    · apply mul_le_mul_of_nonneg_right _ hR
      rw [Fintype.card_fin] at hdet ⊢
      exact mul_le_mul hsB hdet
        (mul_nonneg (by positivity) (prod_nonneg fun j _ => zero_le_one.trans (size_one _))) hb
    · exact lt_of_lt_of_le (by linarith only [hx', (le_abs_self _).trans hrx]) (le_abs_self _)
  have hEy (y) (hy : y ∈ E) : ∀ j, |(y j:ℝ)| ≤ b j := by
    obtain ⟨z, _, rfl⟩ := hE y hy
    exact fun j => iaff_le (k j) z
  obtain ⟨c, hc, hne, hzero⟩ := isolate_rows E (u x) b v R hR (fun j => size_one (k j))
    hEy (fun j => iaff_le (k j) x) he ht
  refine ⟨fun i => ∑ j, c j * k j i, ?_, ?_, ?_⟩
  · exact (size_combination k c B hsB hk (fun j => (hc j).trans hdet)).trans (budget hL)
  · rw [combination]
    exact hne
  · intro z hz
    rw [combination]
    exact hzero _ (mem_image_of_mem u (mem_filter.mpr ⟨mem_univ z, hz⟩))

#print axioms Chow.Q.isolate
end
end Chow.Q
