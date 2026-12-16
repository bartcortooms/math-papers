import QShortTarget
import Mathlib.Data.Int.Interval

/-!
Partition the frequency grid into boxes. Subtracting a representative
of each occupied box puts the whole box injectively in the same finite
set of short integer differences. We retain the origin even if the grid
is empty.
-/
namespace Chow.Q.Cloud
noncomputable section
open Finset
variable {d : ℕ}

private def index (p n : ℕ) (u : Vec d) : Vec d :=
  fun i => u i * n / (p:ℤ)

private def diffs (p n : ℕ) (A : Finset (Vec d)) : Finset (Vec d) :=
  insert 0 (((A ×ˢ A).filter fun z => index p n z.1 = index p n z.2).image
    fun z => z.1 - z.2)

private lemma index_mem (x p n : ℤ) (hp : 0 < p) (hn : 0 < n) (hx : 0 ≤ x ∧ x < p) :
    x * n / p ∈ Ico 0 n := by
  refine mem_Ico.mpr ⟨Int.ediv_nonneg (mul_nonneg hx.1 hn.le) hp.le, ?_⟩
  apply lt_of_mul_lt_mul_right _ hp.le
  exact (Int.ediv_mul_le _ hp.ne').trans_lt ((mul_lt_mul_of_pos_right hx.2 hn).trans_eq
    (mul_comm p n))

private lemma close (x y p n : ℤ) (hp : 0 < p) (hn : 0 ≤ n)
    (he : x * n / p = y * n / p) : |(x:ℝ) - (y:ℝ)| * (n:ℝ) ≤ (p:ℝ) := by
  have heq : (x-y) * n = x*n % p - y*n % p := by
    have hx := Int.emod_add_mul_ediv (x*n) p
    have hy := Int.emod_add_mul_ediv (y*n) p
    rw [he] at hx
    rw [sub_mul]
    omega
  have h : |(x-y) * n| ≤ p := by
    rw [heq, abs_le]
    have hx := Int.emod_nonneg (x*n) hp.ne'
    have hy := Int.emod_nonneg (y*n) hp.ne'
    have hx' := Int.emod_lt_of_pos (x*n) hp
    have hy' := Int.emod_lt_of_pos (y*n) hp
    omega
  rw [← abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ) by exact_mod_cast hn), ← abs_mul]
  exact_mod_cast h

private lemma cover (p n : ℕ) (A : Finset (Vec d)) (hp : 0 < p) (hn : 0 < n)
    (ha : ∀ a ∈ A, ∀ j, 0 ≤ a j ∧ a j < (p:ℤ)) :
    A.card ≤ n^d * (diffs p n A).card := by
  let boxes : Finset (Vec d) := Fintype.piFinset (fun _ : Fin d => Ico (0:ℤ) (n:ℤ))
  have hm : Set.MapsTo (index p n) (A : Set (Vec d)) (boxes : Set (Vec d)) := by
    intro a h
    exact Fintype.mem_piFinset.mpr fun j =>
      index_mem _ _ _ (by exact_mod_cast hp) (by exact_mod_cast hn) (ha a h j)
  calc
    _ = ∑ z ∈ boxes, (A.filter fun a => index p n a = z).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _z ∈ boxes, (diffs p n A).card := by
      apply sum_le_sum
      intro z _
      rcases (A.filter fun a => index p n a = z).eq_empty_or_nonempty with h | ⟨b, hb⟩
      · simp [h]
      obtain ⟨hbA, hbz⟩ := mem_filter.mp hb
      apply card_le_card_of_injOn (fun a => a - b)
      · intro a ha'
        obtain ⟨haA, haz⟩ := mem_filter.mp ha'
        exact mem_insert_of_mem (mem_image.mpr
          ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨haA,hbA⟩, haz.trans hbz.symm⟩, rfl⟩)
      · intro a _ a' _ he
        simpa using he
    _ = _ := by simp [boxes, Int.card_Ico]

variable {ι : Type} [Fintype ι]

private lemma normalized (B : Matrix ι (Fin d) ℤ) (u : Vec d) (p : ℕ) :
    energy (liftW B (fun i => (u i:ℝ) / p)) = sqLift B u / (p:ℝ)^2 := by
  simp only [sqLift, energy, liftW, realVec, ← mul_div_assoc, ← sum_div, div_pow]

theorem grid_cloud (hg : Grid) [DecidableEq ι] (B : Matrix ι (Fin d) ℤ)
    (L : ℕ) (hL : 1000 ≤ L) (hd : d ≤ L) (hs : small B L) :
    let p := modulus L
    ∃ H : Finset (Vec d), 0 ∈ H ∧
      (∀ u ∈ H, sqLift B u ≤ (p:ℝ)^2 * (L:ℝ)^10) ∧
      ∀ y, prob (fun x => view B x = y) ≤
        2 * (10 * (L:ℝ))^d * H.card / (p:ℝ)^d := by
  intro p
  have hp : 0 < p := Nat.pow_pos (by decide : 0 < 2)
  have hn : 0 < 10*L := by omega
  obtain ⟨A, ha, he, hatom⟩ := hg ι L d B hL hd hs
  let H := diffs p (10*L) A
  have hzero : 0 ∈ H := mem_insert_self _ _
  refine ⟨H, hzero, ?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp [sqLift, energy, liftW, realVec]
      positivity
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hu
    obtain ⟨hpair, hindex⟩ := mem_filter.mp hab
    obtain ⟨ha', hb'⟩ := mem_product.mp hpair
    have hclose (j : Fin d) : |(a j:ℝ) - (b j:ℝ)| * (10 * (L:ℝ)) ≤ p := by
      have hh := close (a j) (b j) (p:ℤ) ((10*L:ℕ):ℤ) (by exact_mod_cast hp)
        (by positivity) (congrFun hindex j)
      simpa using hh
    rw [mul_comm, ← div_le_iff₀ (by positivity), ← normalized]
    simp only [Pi.sub_apply, Int.cast_sub]
    exact he a ha' b hb' hclose
  · intro y
    refine (hatom y).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hc : (A.card:ℝ) ≤ (10*(L:ℝ))^d * H.card := by
      exact_mod_cast cover p (10*L) A hp hn ha
    have h1 : (1:ℝ) ≤ (10*(L:ℝ))^d * H.card := by
      exact_mod_cast (show 1 ≤ (10*L)^d * H.card from
        Nat.mul_pos (Nat.pow_pos hn) (card_pos.mpr ⟨0,hzero⟩))
    linarith

end
end Chow.Q.Cloud
