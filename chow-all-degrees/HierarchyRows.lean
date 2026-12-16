import ChowPrevious
import ChowTotal
import ChowCharacters
import ChowChain
import ChowSeparator

namespace Chow
noncomputable section

namespace Lower

theorem hierarchy_obstruction : Obstruction := by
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
end
end Chow
