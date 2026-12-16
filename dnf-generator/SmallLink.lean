import ExpectedBias
import SmallMain
import SmallWide
/-! Proof of the mathlib-only public statements. -/
namespace SmallBias
open Finset
open scoped Classical
noncomputable section

private theorem toBias {n D : ℕ} {t : ℝ} {P : (Fin n → Bool) → ℝ}
    (h : Bias P D t) : DL.biasAt P D t := by
  intro S hs hk
  have root : Real.sqrt ((1:ℝ)/2*(1-1/2)) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have he (b : Bool) : DL.xi (1/2) b = if b then 1 else -1 := by
    unfold DL.xi
    rw [root]
    cases b <;> norm_num [DL.bit]
  simpa only [DL.fc, DL.char, DL.fair, he, one_mul] using h S hs hk

private theorem uniform {n : ℕ} (x : Fin n → Bool) :
    DL.law DL.fair x = (1/2:ℝ)^n := by
  simp only [DL.law, DL.bm, DL.fair, show (1:ℝ)-1/2 = 1/2 by norm_num,
    ite_self, prod_const, card_univ, Fintype.card_fin]

theorem winners : WinnerBound := by
  intro n m w d vars val P A t hw hd width cover hn hm ht ht1 hP
  let choices (x : Fin n → Bool) := univ.filter (fun j => ∀ i ∈ vars j, x i = val j i)
  have ex (x : Fin n → Bool) : (choices x).Nonempty := by
    obtain ⟨j,hj⟩ := cover x
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let R : DL.Rules (Fin n) m w :=
    { vars := vars, val := val, width := width
      win := fun x => (choices x).min' (ex x)
      hit := fun x => (mem_filter.mp (min'_mem (choices x) (ex x))).2
      first := fun x j hj => min'_le (choices x) j (mem_filter.mpr ⟨mem_univ _,hj⟩) }
  let b := fun j : Fin m => if j ∈ A then (1:ℝ) else 0
  have hb (j : Fin m) : |b j| ≤ 1 := by by_cases hj : j ∈ A <;> simp [b, hj]
  have winner (x : Fin n → Bool) : (∃ j ∈ A, (∀ i ∈ vars j, x i = val j i) ∧
        ∀ l < j, ¬ (∀ i ∈ vars l, x i = val l i)) ↔ R.win x ∈ A := by
    constructor
    · rintro ⟨j,hj,hit,first⟩
      have h := le_antisymm (R.first x j hit) (le_of_not_gt fun h => first _ h (R.hit x))
      exact h.symm ▸ hj
    · intro hx
      exact ⟨_,hx,R.hit x,fun l hl hh => (not_le_of_gt hl) (R.first x l hh)⟩
  have h := DL.first_bias R hw d hd P hn hm t ht ht1 (toBias hP) b hb
  simpa only [b, uniform, mul_ite, mul_one, mul_zero, winner] using h

theorem dnfs : ArbitraryDNF := by
  intro n s w d vars val P t hw hd hn hm ht ht1 hP
  have h := DL.wide_bias vars val (show w ≤ 2*d+2*w by omega) P hn hm (toBias hP)
    (fun R b hb => DL.first_bias R hw d hd P hn hm t ht ht1 (toBias hP) b hb)
  simpa only [uniform, DL.dnf, mul_ite, mul_one, mul_zero] using h

#print axioms winners
#print axioms dnfs
end
end SmallBias
