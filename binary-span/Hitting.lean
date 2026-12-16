import ProductSpread

/-!
Amplify by repeating a cap when too much mass would be lost.
The proof never needs a product of copies of the family.
-/
namespace SharpSpan
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
variable {A : Finset (Finset α)} {s : ℕ} {C W : Finset α} {r γ p : ℝ}

def reserve (s : ℕ) : ℝ := (1/2:ℝ)^s
def potential (s : ℕ) : ℝ := (1-reserve s)/8

theorem reserve_pos (s : ℕ) : 0 < reserve s := by unfold reserve; positivity
theorem reserve_le (s : ℕ) : reserve s ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem potential_pos (s : ℕ) : 0 ≤ potential s :=
  div_nonneg (sub_nonneg.mpr (reserve_le _)) (by norm_num)

private theorem half_step (hs : 0 < s) : 2*reserve s ≤ reserve (s/2) := by
  have hh : reserve s ≤ reserve (s/2+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold reserve at *
  rw [pow_succ] at hh
  linarith

private theorem retry_cost (hs : 0 < s) :
    potential (s/2) + (2:ℝ)^s * ((1/4:ℝ)^s/8) ≤ potential s := by
  rw [← mul_div_assoc, ← mul_pow, show (2:ℝ)*(1/4) = 1/2 by norm_num]
  unfold potential
  simpa only [reserve] using (show (1-reserve (s/2))/8+reserve s/8 ≤ (1-reserve s)/8
    by linarith only [half_step hs])

omit [Fintype α] in
private theorem keep (m : SpreadLaw A r) (C W : Finset α) (s : ℕ) :
    missing m (C ∪ W) s ≤ missing m C s := by
  apply sum_le_sum
  intro L hl
  by_cases h : live A C s L
  · simp [h,live_more h W]
  · rw [if_neg h]
    split; exact m.pos L hl; exact le_rfl

omit [Fintype α] in
private theorem advance (m : SpreadLaw A r) (C W : Finset α) (s : ℕ) (hs : 0 < s)
    (start : missing m C s < reserve s) (h : loss m C W s < reserve s) :
    missing m (C ∪ W) (s/2) < reserve (s/2) := by
  have le : missing m (C ∪ W) (s/2) ≤ missing m C s + loss m C W s := by
    unfold missing loss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro L hl
    have hp := m.pos L hl
    by_cases h1 : live A C s L <;> by_cases h2 : live A (C ∪ W) (s/2) L <;> simp [h1,h2,hp]
  exact le.trans_lt ((add_lt_add start h).trans_le (by rw [← two_mul]; exact half_step hs))

def misses (A : Finset (Finset α)) (C : Finset α) (p : ℝ) :=
  ∑ W : Finset α, weight p W * (if hit A bit (C ∪ W) then (0:ℝ) else 1)

theorem misses_le_one (A : Finset (Finset α)) (C : Finset α) (hp : 0 ≤ p) (h : p ≤ 1) :
    misses A C p ≤ 1 := by
  refine le_trans ?_ (weight_sum (α := α) p).le
  apply sum_le_sum
  intro W _
  exact mul_le_of_le_one_right (weight_nonneg hp h W) (by split <;> norm_num)

private theorem zero_cap (m : SpreadLaw A r) (C : Finset α) (p : ℝ)
    (start : missing m C 0 < reserve 0) : misses A C p = 0 := by
  have ex : ∃ L ∈ A, live A C 0 L := by
    by_contra! h
    have he : missing m C 0 = 1 := by
      unfold missing
      rw [← m.total]
      exact sum_congr rfl fun L hL => if_neg (h L hL)
    simp [he,reserve] at start
  obtain ⟨L,_,T,hT,_,hc⟩ := ex
  have ht := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  apply sum_eq_zero
  intro W _
  have hx : hit A bit (C ∪ W) := by
    refine ⟨T,hT,?_⟩
    intro i hi
    have mem : i ∈ C := by
      by_contra hi'
      have f := mem_sdiff.mpr ⟨hi,hi'⟩
      simp [ht] at f
    simp [bit,mem]
  simp [hx]

theorem expose (A : Finset (Finset α)) (C : Finset α) (γ p : ℝ) :
    misses A C (γ + (1-γ)*p) = ∑ W, weight γ W * misses A (C ∪ W) p := by
  unfold misses
  rw [union_law γ p (fun S => if hit A bit (C ∪ S) then (0:ℝ) else 1)]
  simp_rw [union_assoc]

/-- At cap s with d halvings and e spare rounds the miss probability is at most
(1 - 2⁻ˢ) 2⁻ᵉ / 8. A failed trial reduces e, while a success reduces d. -/
theorem retry (m : SpreadLaw A r) (hr : 0 < r) (g0 : 0 < γ) (g1 : γ < 1)
    (budget : 64 ≤ γ*r) (n d e : ℕ) (count : n = d+e)
    (depth : s < 2^d) (start : missing m C s < reserve s)
    (hp : (n:ℝ)*γ ≤ p) (p1 : p ≤ 1) :
    misses A C p ≤ reserve e * potential s := by
  induction n generalizing d e s C p with
  | zero =>
    have hd : d = 0 := by omega
    rw [hd,pow_zero] at depth
    have hs : s = 0 := by omega
    subst s
    rw [zero_cap m C p start]
    exact mul_nonneg (reserve_pos _).le (potential_pos _)
  | succ n ih =>
    by_cases hs : s = 0
    · subst s
      rw [zero_cap m C p start]
      exact mul_nonneg (reserve_pos _).le (potential_pos _)
    have hpos : 0 < s := by omega
    have hd : d ≠ 0 := by
      intro hd
      rw [hd,pow_zero] at depth
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    let q := (p-γ)/(1-γ)
    have den := sub_pos.mpr g1
    rw [Nat.cast_succ,add_mul,one_mul] at hp
    have ng : 0 ≤ (n:ℝ)*γ := by positivity
    have q0 : (n:ℝ)*γ ≤ q := by
      apply (le_div_iff₀ den).mpr
      exact (mul_le_of_le_one_right ng (by linarith : 1-γ ≤ 1)).trans (by linarith)
    have q1 : q ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
    have ep : p = γ + (1-γ)*q := by
      dsimp [q]
      field_simp
      ring
    have bound (W : Finset α) :
        misses A (C ∪ W) q ≤ reserve e * (potential (s/2) + 2^s * loss m C W s) := by
      by_cases good : loss m C W s < reserve s
      · have dep : s/2 < 2^d := by rw [pow_succ] at depth; omega
        have h := ih d e (by omega) dep (advance m C W s hpos start good) q0 q1
        exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (loss_pos m C W s))) (reserve_pos _).le)
      · have cost : 1 ≤ (2:ℝ)^s * loss m C W s := by
          have h := mul_le_mul_of_nonneg_left (le_of_not_gt good) (by positivity : 0 ≤ (2:ℝ)^s)
          simpa [reserve, ← mul_pow] using h
        have h : misses A (C ∪ W) q ≤ reserve e := by
          cases e with
          | zero => simpa [reserve] using misses_le_one A (C ∪ W) (ng.trans q0) q1
          | succ t =>
            have retryStart := (keep m C W s).trans_lt start
            have hi := ih (d+1) t (by omega) depth retryStart q0 q1
            apply hi.trans
            have hpot : potential s ≤ 1/2 := by unfold potential; linarith [reserve_pos s]
            simpa [reserve, pow_succ] using mul_le_mul_of_nonneg_left hpot (reserve_pos t).le
        exact h.trans (le_mul_of_one_le_right (reserve_pos e).le
          (cost.trans (le_add_of_nonneg_left (potential_pos _))))
    rw [ep,expose]
    calc
      _ ≤ ∑ W, weight γ W * (reserve e * (potential (s/2) + 2^s * loss m C W s)) :=
        sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (bound W) (weight_nonneg g0.le g1.le _)
      _ = reserve e * (potential (s/2) + 2^s * ∑ W, weight γ W * loss m C W s) := by
        simp_rw [mul_left_comm (weight γ _) (reserve e), mul_add, mul_left_comm (weight γ _) ((2:ℝ)^s)]
        rw [sum_add_distrib]
        simp_rw [← mul_sum, ← sum_mul, weight_sum, one_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (reserve_pos _).le
        exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (expected_loss m C s g0 g1.le hr budget) (by positivity : 0 ≤ (2:ℝ)^s)) _) (retry_cost hpos)

end
end SharpSpan
