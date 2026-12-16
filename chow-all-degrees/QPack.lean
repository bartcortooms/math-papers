import QPackHalf
import Mathlib.Data.Real.Archimedean

/-! A rank-sensitive packing bound. Recall that the lifted size of a
generator is one plus the sum of the absolute values of its entries. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace PackProof

private theorem product_step {g h a b R : ℝ} {m r : ℕ} (hm : m ≤ r)
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hcard : g ≤ 2^r * h)
    (hold : h^2 * a ≤ ((4*(R/2))^2)^m) (hnew : b ≤ a * ((2*R)^2)^(r-m)) :
    g^2 * b ≤ ((4*R)^2)^r := by
  rw [show 4*(R/2) = 2*R by ring] at hold
  calc
    _ ≤ (2^r * h)^2 * (a * ((2*R)^2)^(r-m)) :=
      mul_le_mul (pow_le_pow_left₀ hg hcard 2) hnew hb (sq_nonneg _)
    _ = (2^2)^r * (h^2 * a) * ((2*R)^2)^(r-m) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm r 2, pow_mul]
      ring
    _ ≤ (2^2)^r * ((2*R)^2)^m * ((2*R)^2)^(r-m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hold (by positivity))
        (pow_nonneg (sq_nonneg _) _)
    _ = _ := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm, ← mul_pow, ← mul_pow,
        show 2*(2*R) = 4*R by ring]

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- In the actual span of the differences one obtains the cardinality
bound simultaneously with a family of short integral generators. -/
theorem pack_span (B : Matrix ι (Fin d) ℤ) (hB : basisRows B)
    (n : ℕ) (R : ℝ) (hr : 0 ≤ R) (hn : R < (n : ℝ) + 1)
    (G : Finset (Vec d)) (hG : G.Nonempty)
    (h : ∀ x ∈ G, ∀ y ∈ G, sqLift B (x-y) ≤ R^2) :
    (G.card : ℝ) ≤ (2*R)^Module.finrank ℝ (directions G) ∧
      ∃ (s : ℕ) (k : Fin s → Vec d), s ≤ Module.finrank ℝ (directions G) ∧
        generates k (directions G) ∧
        (G.card : ℝ)^2 * cost B k ≤ ((4*R)^2)^Module.finrank ℝ (directions G) := by
  induction n using Nat.strong_induction_on generalizing R G with
  | h n ih =>
    by_cases hlt : R < 1
    · obtain ⟨hc, hd⟩ := small_radius B hB G hG R hr hlt h
      rw [hc, hd]
      refine ⟨by simp, 0, Fin.elim0, Nat.zero_le _, ?_, by simp [cost]⟩
      intro v hv
      rw [Submodule.mem_bot] at hv
      exact ⟨Fin.elim0, by simpa using hv⟩
    have hR : 1 ≤ R := le_of_not_gt hlt
    obtain ⟨H, hH, hsub, hhalf, hcard⟩ := halve B G R hG h
    have hdim := Submodule.finrank_mono hsub
    cases n with
    | zero => simp at hn; exact (hlt hn).elim
    | succ n =>
      have hnext : R / 2 < (n : ℝ) + 1 := by
        push_cast at hn
        linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨hc, s, k, hs, hk, hp⟩ :=
        ih n (Nat.lt_succ_self _) (R/2) (by positivity) hnext H hH hhalf
      obtain ⟨t, l, ht, hl, hprod⟩ := extend G B R hR h _ hsub k hk hs
      refine ⟨?_, t, l, ht, hl, product_step hdim (by positivity) (cost_nonneg _ _)
        hcard hp hprod⟩
      rw [show 2*(R/2) = R by ring] at hc
      rw [mul_pow]
      exact hcard.trans (mul_le_mul_of_nonneg_left
        (hc.trans (pow_le_pow_right₀ hR hdim)) (by positivity))

end PackProof
open PackProof

theorem pack : Pack := by
  intro ι _ _ d B E G R hB hR hG hm h hbig
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨hc, s, k, hs, hk, hp⟩ :=
    pack_span B hB n R (by linarith) (by linarith) G hG h
  have he : directions G = ann E := by
    refine Submodule.eq_of_le_of_finrank_le (directions_le hm) ?_
    by_contra! hlt
    exact (hbig (by omega)).not_ge
      (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  rw [he] at hs hk hp
  have hd : Module.finrank ℝ (ann E) ≤ d := by simpa [Row] using (ann E).finrank_le
  refine ⟨s, k, hs.trans hd, ?_, ?_⟩
  · rw [pow_mul]
    exact hp
  · intro v hv
    obtain ⟨t, ht⟩ := hk v hv
    refine ⟨t, fun i => ?_⟩
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, realVec] using congrFun ht i

#print axioms Chow.Q.pack

end
end Chow.Q
