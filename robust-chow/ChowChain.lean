import ChowLowerTarget
import Mathlib.Tactic.Positivity

/-! Positive integer combinations along the binary ordering of characters. -/
namespace Chow.Lower
noncomputable section
open Finset

variable {k : ℕ}

private theorem seed_bank (J : Word k) (h : rank J = 1) : bank J = 0 := by
  refine sum_eq_zero fun S _ => ?_
  split
  · have hc : S.card ≤ rank S := by
      unfold rank
      rw [card_eq_sum_ones]
      exact sum_le_sum fun i _ => Nat.succ_le_of_lt (by positivity)
    omega
  · rfl

private theorem next_bank (I J : Word k) (hIJ : rank I < rank J)
    (hgap : ∀ S : Word k, rank I < rank S → rank S ≤ rank J → 2 ≤ S.card → S = J) :
    bank J = bank I + (J.card - 2) := by
  have step (S : Word k) :
      (if rank S ≤ rank J then S.card - 2 else 0) =
        (if rank S ≤ rank I then S.card - 2 else 0) + (if S = J then J.card - 2 else 0) := by
    by_cases h : S = J
    · subst S
      simp [not_le.mpr hIJ]
    rw [if_neg h, add_zero]
    by_cases hs : rank S ≤ rank I
    · rw [if_pos hs, if_pos (hs.trans hIJ.le)]
    rw [if_neg hs]
    split
    · rename_i hsj
      have hsmall : ¬2 ≤ S.card := fun hlarge =>
        h (hgap S (lt_of_not_ge hs) hsj hlarge)
      omega
    · rfl
  unfold bank
  simp_rw [step]
  rw [sum_add_distrib]
  simp

private theorem append_cells {α : Type} [Fintype α] (a : Addr k → ℝ)
    (I J : Word k) (c : Cube (Addr k) → ℕ) (hc : Certified a c (wal I))
    (m : ℕ) (z : α → Cube (Addr k)) (hz : ∀ v, 0 < lin a (z v))
    (heq : ∀ u, (m : ℝ) * wal I u + (∑ v, bit (z v u)) = wal J u) :
    ∃ c' : Cube (Addr k) → ℕ, Certified a c' (wal J) ∧ m * (∑ x, c x) ≤ ∑ x, c' x := by
  let e (x : Cube (Addr k)) : ℕ := ∑ v, if z v = x then 1 else 0
  have cells (u : Addr k) : (∑ x, (e x : ℝ) * bit (x u)) = ∑ v, bit (z v u) := by
    simp only [e, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp
  refine ⟨fun x => m * c x + e x, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    by_contra hn
    have hcx : c x = 0 := by
      by_contra hne
      exact hn (hc.1 x hne)
    have hzx (v : α) : z v ≠ x := by
      intro he
      exact hn (he ▸ hz v)
    exact hx (by simp [e, hcx, hzx])
  · intro u
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, sum_add_distrib,
      ← mul_sum, hc.2 u, cells u]
    exact heq u
  · rw [sum_add_distrib, ← mul_sum]
    exact Nat.le_add_right _ _

theorem chain : Previous → Characters → Chain := by
  intro prev chars k a ha J
  induction J using WellFounded.induction (measure (rank (k := k))).wf with
  | h J ih =>
    intro hv
    rcases hv with hJ | hJ
    · obtain ⟨I, hi, hIJ, hsize, hgap⟩ := prev k J hJ
      obtain ⟨c, hc, hmass⟩ := ih I hIJ hi
      obtain ⟨z, hz, heq⟩ := chars.2 k I J hIJ
      let t := (I ∩ J).card
      have hstep : t = (J.card - 2) + 1 := by unfold t; omega
      have hmul : 2^(J.card - 2) ≤ 2^t - 1 := by
        rw [hstep, pow_succ]
        have hpos : 0 < (2 : ℕ)^(J.card - 2) := by positivity
        omega
      have hcast : ((2^t - 1 : ℕ) : ℝ) = (2 : ℝ)^t - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity)), Nat.cast_pow]
        norm_num
      obtain ⟨c', hc', hmass'⟩ := append_cells a I J c hc (2^t - 1) z
        (fun v => ha J _ (hz v)) (by rw [hcast]; exact heq)
      refine ⟨c', hc', ?_⟩
      rw [next_bank I J hIJ hgap, pow_add, mul_comm]
      exact (Nat.mul_le_mul hmul hmass).trans hmass'
    · obtain ⟨x, hx, hw⟩ := chars.1 k J
      refine ⟨fun y => if x = y then 1 else 0, ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        have he : x = y := by simpa using hy
        exact he ▸ ha J x hx
      · intro u
        simp [hw]
      · simp [seed_bank J hJ]

#print axioms chain

end
end Chow.Lower
