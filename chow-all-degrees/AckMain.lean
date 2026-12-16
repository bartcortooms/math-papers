import UAckLower
import UAckUpper

/-! Ackermann form of the finite bounds. -/
namespace Hierarchy
noncomputable section

private theorem from_compare {d₀ c : ℕ} (h : 2 ≤ d₀)
    (compare : ∀ r j : ℕ, d₀ ≤ r → bits r (start r+j) ≤ ack (r+2) (j+c)) :
    AckUpperFrom (d₀+1) (5+c) := by
  intro d L hd ι _ _ p g hp hg _ hm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hc := compare r (L+5) (by omega)
  rw [← Nat.add_assoc, Nat.add_assoc L] at hc
  refine le_trans ?_ (Chow.Deg.uniform_upper r L (by omega) ι p g hp hg hm)
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hc)) _

theorem ack_upper : AckUpper :=
  ⟨from_compare le_rfl bits_ack_upper, from_compare (by decide) bits_ack_upper_three,
    from_compare (by decide) bits_ack_upper_two⟩

#print axioms Hierarchy.ack_upper
#print axioms Hierarchy.ack_lower
#print axioms Hierarchy.no_primitive_budget

end
end Hierarchy

