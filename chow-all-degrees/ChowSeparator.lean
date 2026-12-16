import ChowLowerTarget
import Mathlib.Data.Finset.Max

/-! A finite lexicographic separator for positive leading Walsh characters. -/

namespace Chow.Lower
noncomputable section
open Finset

private theorem separate_below {k : ℕ} (hi : Function.Injective (rank (k := k))) (t : ℕ) :
    ∃ a : Addr k → ℝ, ∀ (S : Word k) (x : Cube (Addr k)),
      rank S < t → lead S x → 0 < lin a x := by
  induction t with
  | zero =>
    exact ⟨0, fun S _ h _ => False.elim (Nat.not_lt_zero (rank S) h)⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih
    by_cases h : ∃ J : Word k, rank J = t
    · obtain ⟨J, hJ⟩ := h
      -- Only the inputs with leading rank t need a new positive score.
      -- On all lower ranks the new character has zero inner product.
      let q (x : Cube (Addr k)) : ℝ := -lin a x / lin (wal J) x
      obtain ⟨x₀, _, hmax⟩ := exists_max_image univ q univ_nonempty
      let m := q x₀ + 1
      refine ⟨fun u => a u + m * wal J u, ?_⟩
      intro S x hs hx
      have hlin : lin (fun u => a u + m * wal J u) x =
          lin a x + m * lin (wal J) x := by
        simp only [lin, add_mul, mul_assoc, sum_add_distrib, Finset.mul_sum]
      rw [hlin]
      by_cases hlt : rank S < t
      · rw [hx.2 J (by omega), mul_zero, add_zero]
        exact ha S x hlt hx
      · have heq : S = J := hi (by omega)
        subst S
        have hq : q x < m := (hmax x (mem_univ x)).trans_lt (lt_add_one _)
        exact neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hx.1).mp hq)
    · refine ⟨a, fun S x hs hx => ha S x ?_ hx⟩
      have hne : rank S ≠ t := fun heq => h ⟨S, heq⟩
      omega

theorem separator : (∀ {k : ℕ}, Function.Injective (rank (k := k))) → Separator := by
  intro hi k
  obtain ⟨J, _, hmax⟩ := exists_max_image univ (rank (k := k)) univ_nonempty
  obtain ⟨a, ha⟩ := separate_below hi (rank J + 1)
  exact ⟨a, fun S x hx => ha S x (Nat.lt_succ_of_le (hmax S (mem_univ S))) hx⟩

#print axioms separator

end
end Chow.Lower
