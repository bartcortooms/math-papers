import QShortTarget
import Mathlib.Data.Int.Interval

/-!
Enlarge a finite set of short integer vectors by tiling with disjoint residue
boxes. The box at zero supplies a spanning set. Cauchy–Schwarz bounds the
energy cost of the new coordinates using only the column estimates.
-/
namespace Chow.Q.Cloud
noncomputable section
open Finset
variable {d M : ℕ}

private def residues (d M : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ : Fin d => Ico (0:ℤ) (M:ℤ))

private def tile (M : ℕ) (u : Vec d × Vec d) : Vec d :=
  fun i => u.2 i + (M:ℤ) * u.1 i

private def fill (M : ℕ) (H : Finset (Vec d)) :=
  (H ×ˢ residues d M).image (tile M)

private lemma residue_mem (z : Vec d) :
    z ∈ residues d M ↔ ∀ i, 0 ≤ z i ∧ z i < (M:ℤ) := by
  simp [residues, Fintype.mem_piFinset]

private lemma fill_card (H : Finset (Vec d)) (hM : 0 < M) :
    (fill M H).card = H.card * M^d := by
  have inv (u z : Vec d) (hz : z ∈ residues d M) (i : Fin d) :
      tile M (u,z) i % M = z i := by
    obtain ⟨hl,hh⟩ := (residue_mem z).mp hz i
    exact (Int.add_mul_emod_self_left _ _ _).trans (Int.emod_eq_of_lt hl hh)
  have hinj : Set.InjOn (tile M) (↑(H ×ˢ residues d M) : Set (Vec d × Vec d)) := by
    rintro ⟨u,z⟩ h ⟨u',z'⟩ h' he
    have hz : z = z' := by
      funext i
      rw [← inv u z (mem_product.mp h).2 i, he, inv u' z' (mem_product.mp h').2 i]
    subst z'
    have hm : (M:ℤ) ≠ 0 := by positivity
    have hu : u = u' := by
      funext i
      exact mul_left_cancel₀ hm (add_left_cancel (congrFun he i))
    rw [hu]
  rw [fill, card_image_of_injOn hinj, card_product]
  simp [residues, Int.card_Ico]

private lemma from_zero (H : Finset (Vec d)) (hH : 0 ∈ H) (z : Vec d)
    (hz : ∀ i, 0 ≤ z i ∧ z i < (M:ℤ)) : z ∈ fill M H :=
  mem_image.mpr ⟨(0,z), mem_product.mpr ⟨hH, (residue_mem z).mpr hz⟩, by
    funext j
    simp [tile]⟩

private lemma fill_span (H : Finset (Vec d)) (hH : 0 ∈ H) (hM : 2 ≤ M) :
    spans (fill M H) := by
  intro v hv
  funext j
  let e : Vec d := fun k => if j = k then 1 else 0
  have he : e ∈ fill M H := by
    apply from_zero H hH
    intro k
    unfold e
    split <;> omega
  simpa [eval, e, ite_mul] using hv e he

variable {ι : Type} [Fintype ι]

private lemma residue_energy (B : Matrix ι (Fin d) ℤ) (p : ℝ)
    (hb : ∀ j, ∑ i, (B i j:ℝ)^2 ≤ p^2) (z : Vec d) (hz : z ∈ residues d M) :
    sqLift B z ≤ (d:ℝ)^2 * (M:ℝ)^2 * p^2 := by
  have hres : ∑ j, (z j:ℝ)^2 ≤ (d:ℝ) * (M:ℝ)^2 := by
    calc
      _ ≤ ∑ _j : Fin d, (M:ℝ)^2 := by
        apply sum_le_sum
        intro j _
        obtain ⟨hl, hh⟩ := (residue_mem z).mp hz j
        exact pow_le_pow_left₀ (by exact_mod_cast hl) (by exact_mod_cast hh.le) _
      _ = _ := by simp
  have hB : ∑ i, ∑ j, (B i j:ℝ)^2 ≤ (d:ℝ) * p^2 := by
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun j _ => hb j)
  calc
    _ ≤ ∑ i, (∑ j, (B i j:ℝ)^2) * ∑ j, (z j:ℝ)^2 := by
      apply sum_le_sum
      intro i _
      exact sum_mul_sq_le_sq_mul_sq univ (fun j => (B i j:ℝ)) (fun j => (z j:ℝ))
    _ ≤ ((d:ℝ) * p^2) * ((d:ℝ) * (M:ℝ)^2) := by
      rw [← sum_mul]
      exact mul_le_mul hB hres (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private lemma tile_energy (B : Matrix ι (Fin d) ℤ) (M : ℕ) (u z : Vec d) :
    sqLift B (tile M (u,z)) ≤ 2 * sqLift B z + 2 * (M:ℝ)^2 * sqLift B u := by
  have he (i : ι) : liftW B (realVec (tile M (u,z))) i =
      liftW B (realVec z) i + (M:ℝ) * liftW B (realVec u) i := by
    simp only [liftW, realVec, tile, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add,
      sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  unfold sqLift energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [he]
  nlinarith only [sq_nonneg (liftW B (realVec z) i - (M:ℝ) * liftW B (realVec u) i)]

theorem sub_energy (B : Matrix ι (Fin d) ℤ) (x z : Vec d) :
    sqLift B (x-z) ≤ 2 * sqLift B x + 2 * sqLift B z := by
  have he (i : ι) : liftW B (realVec (x-z)) i = liftW B (realVec x) i - liftW B (realVec z) i := by
    simp only [liftW, realVec, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib]
  unfold sqLift energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [he]
  nlinarith only [sq_nonneg (liftW B (realVec x) i + liftW B (realVec z) i)]

theorem fill_cloud (B : Matrix ι (Fin d) ℤ) (p : ℝ) (L M : ℕ)
    (hL : 1000 ≤ L) (hd : d ≤ L) (hM : 2 ≤ M)
    (hb : ∀ j, ∑ i, (B i j:ℝ)^2 ≤ p^2)
    (H : Finset (Vec d)) (hz : 0 ∈ H)
    (hu : ∀ u ∈ H, sqLift B u ≤ p^2 * (L:ℝ)^10) :
    ∃ F : Finset (Vec d), F.Nonempty ∧ spans F ∧ F.card = H.card * M^d ∧
      ∀ x ∈ F, sqLift B x ≤ 4 * (p*M)^2 * (L:ℝ)^10 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hd' : (d:ℝ)^2 ≤ (L:ℝ)^10 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg d) (show (d:ℝ) ≤ L by exact_mod_cast hd) 2).trans
      (pow_le_pow_right₀ hl (by decide))
  have hzero : (0 : Vec d) ∈ fill M H := from_zero H hz 0 (by intro j; simp; omega)
  refine ⟨fill M H, ⟨0,hzero⟩, fill_span H hz hM, fill_card H (by omega), ?_⟩
  intro x hx
  obtain ⟨⟨u,z⟩, h, rfl⟩ := mem_image.mp hx
  obtain ⟨hu',hz'⟩ := mem_product.mp h
  have hr := (residue_energy B p hb z hz').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) (sq_nonneg _))
  apply (tile_energy B M u z).trans
  linarith only [hr, mul_le_mul_of_nonneg_left (hu u hu') (sq_nonneg (M:ℝ))]

end
end Chow.Q.Cloud
