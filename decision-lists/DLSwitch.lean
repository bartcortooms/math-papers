import DLSwitchCore
import DLProb
import DLTree

/-! A common switching estimate for every observable of the first matching rule. -/
namespace DL
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {m w : ℕ}

theorem switching (R : Rules α m w) (hw : 1 ≤ w) (p : α → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    ∃ L : Res α → ℕ, (∀ r, GoodDegree R r (L r)) ∧
      (∑ r, rlaw (1/(128*(w:ℝ))) p r * (2:ℝ)^(L r)) ≤ 2 := by
  obtain ⟨L, x, hdeg, h0, hs⟩ := tree R
  refine ⟨L, hdeg, ?_⟩
  have hex := Switch.exists_code R hw L x h0 hs
  let E := fun r => (hex r).choose
  let code := fun r => (hex r).choose_spec.choose
  have henc (r : Res α) : Switch.Enc R hw r (E r) (code r) :=
    (hex r).choose_spec.choose_spec.1
  have hlen (r : Res α) : (code r).length = L r :=
    (hex r).choose_spec.choose_spec.2
  apply aggregate hw p hp E code L hlen
  · intro r s he ht
    exact (henc r).unique (henc s) he ht
  · intro r
    obtain ⟨S,hc,hS,hO⟩ := (henc r).starSet
    rw [← hlen r, ← hc]
    exact rlaw_le_fixed hw p hp r (E r) S hS hO

#print axioms switching

end DL
