import ExpectedConsequences
import ChowMain
import ChowInteger
import ChowRound
import ChowPrevious
import ChowTotal
import ChowCharacters
import ChowChain
import ChowSeparator
import ChowLowerTransfer

namespace Chow
noncomputable section

namespace Lower

theorem obstruction : Obstruction := by
  intro k hk
  obtain ⟨J, hv, htot⟩ := total k hk
  obtain ⟨a, ha⟩ := separator (fun {_} {_} {_} h => rank_injective h) k
  obtain ⟨c, hc, hcount⟩ := chain previous characters k a ha J hv
  refine ⟨a, c, wal J, hc, wal_abs J, ?_⟩
  calc
    2 ^ (k * 2 ^ k) ≤ (2 : ℕ) ^ (2 * bank J + 4 * 2 ^ k) :=
      Nat.pow_le_pow_right (by decide) htot
    _ = 2 ^ (4 * 2 ^ k) * (2 ^ bank J)^2 := by rw [pow_add, Nat.mul_comm 2 (bank J),
        pow_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcount 2)
end Lower

private theorem bit_eq (b : Bool) : bit b = ExpectedChow.signBit b := by
  cases b <;> simp [bit, zi, ExpectedChow.signBit]

theorem lower : ExpectedChow.Lower := by
  intro k hk
  simpa only [sgn, lin, bit_eq, energy, corr, avg, ExpectedChow.mean]
    using Lower.lower_chow Lower.obstruction k hk

theorem integer_weights : IntegerWeights :=
  integer_core compression round_exists

theorem integer_approximation : ExpectedChow.IntegerApproximation := by
  intro ι _ _ a t L hL
  simpa only [sgn, lin, bit_eq, sub_neg, prob, err, avg, ExpectedChow.mean]
    using integer_weights ι a t L hL

#print axioms Chow.Lower.obstruction
#print axioms Chow.lower
#print axioms Chow.integer_approximation

end
end Chow
