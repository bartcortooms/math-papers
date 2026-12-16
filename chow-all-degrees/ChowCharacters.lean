import ChowLowerTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Walsh inputs for the obstruction. A function of the bits in S has zero
inner product with every character of higher rank. On a partition cell
the new input equals the higher character, and outside it equals the
negative of the lower one.
-/
namespace Chow.Lower
noncomputable section
open Finset
variable {k : ℕ}

theorem wal_abs (S : Word k) (u : Addr k) : |wal S u| = 1 := by
  rw [wal, abs_prod]
  apply prod_eq_one
  intro i _
  cases h : u i <;> simp [bit, zi]

private lemma wal_mul (S : Word k) (u : Addr k) : wal S u * wal S u = 1 := by
  rw [← sq, ← sq_abs, wal_abs, one_pow]

private lemma encode (f : Addr k → ℝ) (hf : ∀ u, |f u| = 1) :
    ∃ x : Cube (Addr k), ∀ u, bit (x u) = f u := by
  refine ⟨fun u => if 0 ≤ f u then true else false, ?_⟩
  intro u
  by_cases h : 0 ≤ f u
  · have hh := hf u
    rw [abs_of_nonneg h] at hh
    simp [bit, zi, hh]
  · have hh := hf u
    rw [abs_of_neg (lt_of_not_ge h)] at hh
    simp [h, bit, zi]
    linarith

private lemma same_wal (S : Word k) (u u' : Addr k) (h : ∀ i ∈ S, u i = u' i) :
    wal S u = wal S u' :=
  prod_congr rfl fun i hi => congrArg bit (h i hi)

private def changeBit (i : Fin k) (u : Addr k) : Addr k :=
  fun j => if j = i then !(u j) else u j

private lemma change_bijective (i : Fin k) : Function.Bijective (changeBit i) := by
  apply Function.Involutive.bijective
  intro u
  funext j
  by_cases h : j = i <;> simp [changeBit, h]

private lemma change_sign (R : Word k) (i : Fin k) (hi : i ∈ R) (u : Addr k) :
    wal R (changeBit i u) = -wal R u := by
  have he : wal (R.erase i) (changeBit i u) = wal (R.erase i) u := by
    apply same_wal
    intro j hj
    simp [changeBit, (mem_erase.mp hj).1]
  have hb : bit (changeBit i u i) = -bit (u i) := by
    cases h : u i <;> simp [bit, zi, changeBit, h]
  have hp (v : Addr k) : wal R v = wal (R.erase i) v * bit (v i) :=
    (prod_erase_mul R (fun j => bit (v j)) hi).symm
  rw [hp, hp u, he, hb, mul_neg]

private lemma cancel (S R : Word k) (hr : rank S < rank R) (f : Addr k → ℝ)
    (hf : ∀ u u' : Addr k, (∀ i ∈ S, u i = u' i) → f u = f u') :
    ∑ u, wal R u * f u = 0 := by
  have hns : ¬R ⊆ S := by
    intro h
    exact (not_le_of_gt hr) (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _)
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hns
  have hs (u : Addr k) : f (changeBit i u) = f u := by
    apply hf
    intro j hj
    have hji : j ≠ i := fun e => hi' (e ▸ hj)
    simp [changeBit, hji]
  have h := (change_bijective i).sum_comp (fun u => wal R u * f u)
  simp only [hs, change_sign R i hi, neg_mul, sum_neg_distrib] at h
  linarith

private lemma initial (I : Word k) :
    ∃ x : Cube (Addr k), lead I x ∧ ∀ u, bit (x u) = wal I u := by
  obtain ⟨x, hx⟩ := encode (wal I) (wal_abs I)
  refine ⟨x, ⟨?_, ?_⟩, hx⟩
  · simp only [lin, hx, wal_mul]
    exact sum_pos (fun _ _ => zero_lt_one) univ_nonempty
  · intro R hr
    simp only [lin, hx]
    exact cancel I R hr (wal I) (same_wal I)

private def cell (T : Word k) (u : Addr k) : ↥T → Bool := fun i => u i.val

private lemma onto_cell (T : Word k) (v : ↥T → Bool) : ∃ u, cell T u = v := by
  refine ⟨fun i => if h : i ∈ T then v ⟨i, h⟩ else false, ?_⟩
  funext i
  simp [cell]

private lemma same_cell {T S : Word k} (hT : T ⊆ S) (u u' : Addr k)
    (h : ∀ i ∈ S, u i = u' i) : cell T u = cell T u' := by
  funext i
  exact h i.val (hT i.property)

private lemma piecewise_lead (I J T : Word k) (hr : rank I < rank J)
    (hi : T ⊆ I) (hj : T ⊆ J) (v : ↥T → Bool) (x : Cube (Addr k))
    (hx : ∀ u, bit (x u) = if cell T u = v then wal J u else -wal I u) :
    lead J x := by
  let f : Addr k → ℝ := fun u => if cell T u = v then wal J u else 0
  let g : Addr k → ℝ := fun u => if cell T u = v then 0 else wal I u
  have hfg (u : Addr k) : bit (x u) = f u - g u := by
    rw [hx]
    by_cases h : cell T u = v <;> simp [f, g, h]
  have hsum (R : Word k) (hR : rank I < rank R) :
      lin (wal R) x = ∑ u, wal R u * f u := by
    have hg : ∑ u, wal R u * g u = 0 := by
      apply cancel I R hR
      intro u u' h
      simp only [g, same_cell hi u u' h, same_wal I u u' h]
    simp only [lin, hfg, mul_sub, sum_sub_distrib, hg, sub_zero]
  constructor
  · rw [hsum J hr]
    apply sum_pos'
    · intro u _
      by_cases h : cell T u = v <;> simp [f, h, wal_mul]
    · obtain ⟨u, hu⟩ := onto_cell T v
      exact ⟨u, mem_univ _, by simp [f, hu, wal_mul]⟩
  · intro R hR
    rw [hsum R (hr.trans hR)]
    apply cancel J R hR
    intro u u' h
    simp only [f, same_cell hj u u' h, same_wal J u u' h]

private lemma aggregate (I J T : Word k) (z : (↥T → Bool) → Cube (Addr k))
    (hz : ∀ v u, bit (z v u) = if cell T u = v then wal J u else -wal I u)
    (u : Addr k) :
    ((2:ℝ)^T.card - 1) * wal I u + (∑ v, bit (z v u)) = wal J u := by
  have h (v : ↥T → Bool) :
      bit (z v u) = (if cell T u = v then wal J u + wal I u else 0) - wal I u := by
    rw [hz]
    by_cases hv : cell T u = v <;> simp [hv]
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp
  ring

theorem characters : Characters := by
  constructor
  · exact fun _ I => initial I
  intro k I J hr T
  have henc (v : ↥T → Bool) :
      ∃ x : Cube (Addr k), ∀ u, bit (x u) = if cell T u = v then wal J u else -wal I u := by
    apply encode
    intro u
    by_cases h : cell T u = v <;> simp [h, wal_abs]
  choose z hz using henc
  exact ⟨z, fun v => piecewise_lead I J T hr inter_subset_left inter_subset_right v
    (z v) (hz v), aggregate I J T z hz⟩

#print axioms Chow.Lower.characters
end
end Chow.Lower
