import USeedTarget
import DGrowth

/-! Keeping the starting mass independent of the degree. A fixed
linear example multiplied by fresh parity is sufficient in every degree.
For large degrees the denser seed gives the same recursion at mass 1/8. -/
namespace Hierarchy
noncomputable section
open Finset
open Chow.Deg

namespace Uniform

private lemma epsilon_le {m n : ℕ} (h : m ≤ n) : eps n ≤ eps m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem weaken {d m n l k : ℕ} (ex : Witness d m n)
    (hm : m ≤ l) (hn : k ≤ n) : Witness d l k := by
  obtain ⟨ι, _, _, p, D, R, hp, hd, hr, hmass, herr⟩ := ex
  exact ⟨ι, inferInstance, inferInstance, p, D, R, hp, hd, hr,
    (epsilon_le hm).trans hmass, fun x => (herr x).trans
      (div_le_div_of_nonneg_right (epsilon_le hn) (by norm_num))⟩

def Supply (r : ℕ) :=
  ∀ j : ℕ, Witness (r+1) (65538+j) (bits r (start r+j))

theorem original (lin : Linear) {r : ℕ} (supply : Supply r) {u : ℕ}
    (hu : start r ≤ u) : Witness (r+1) u (bits r u) := by
  by_cases h : r = 0
  · subst r
    exact lin _ hu
  · have hs : 65538 ≤ start r := by unfold start; omega
    exact weaken (supply (u-65538)) (by omega) (bits_mono _ (by omega))

theorem from_seed (lin : Linear) (cp : Compose) (r m : ℕ)
    (supply : Supply r) (seed : Witness (r+2) m 65538) (j : ℕ) :
    Witness (r+2) (m+2+j) (bits (r+1) (start (r+1)+j)) := by
  induction j with
  | zero =>
    have h := supply 0
    rw [add_zero, add_zero] at h
    have hu := cp (r+1) m 65538 (bits r (start r)) seed h
    have hi := bits_growth r (start r) le_rfl
    have fresh := original lin supply (show start r ≤ bits r (start r) by omega)
    rw [add_zero,add_zero,bits, show start (r+1) - (start r+1) = 2 by unfold start; omega,
      Function.iterate_succ_apply', Function.iterate_one]
    exact cp (r+1) _ _ _ hu fresh
  | succ j ih =>
    have hi := bits_growth (r+1) (start (r+1)+j) (by omega)
    have hstart : start r ≤ start (r+1) := by unfold start; omega
    have hx := original lin supply (show start r ≤ bits (r+1) (start (r+1)+j) by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc (start (r+1)), bits_step r _ (by omega)]
    exact cp (r+1) _ _ _ ih hx

private theorem standard_seed (lin : Linear) (hl : Lift) (r : ℕ) :
    Witness (r+1) 65536 65538 := by
  induction r with
  | zero =>
    have hb := bits_growth 0 (start 0) le_rfl
    exact weaken (lin (start 0) le_rfl) le_rfl (by unfold start at hb ⊢; omega)
  | succ r ih => exact hl _ _ _ ih

theorem supply_all (lin : Linear) (hl : Lift) (cp : Compose) (r : ℕ) : Supply r := by
  induction r with
  | zero =>
    intro j
    exact weaken (lin (start 0+j) (by omega)) (by unfold start; omega) le_rfl
  | succ r ih =>
    exact from_seed lin cp r 65536 ih (standard_seed lin hl (r+1))

end Uniform
open Uniform

theorem uniform_lower : Linear → Lift → Dense → Compose → Conclude → UniformLower := by
  intro lin hl dense cp finish
  obtain ⟨d₀,hd⟩ := dense 65538
  refine ⟨fun r j _ => finish _ _ _ (supply_all lin hl cp r j), d₀+1, ?_⟩
  intro r j hr
  cases r with
  | zero => omega
  | succ r =>
    exact finish _ _ _ (from_seed lin cp r 1 (supply_all lin hl cp r)
      (hd (r+2) (by omega)) j)

theorem fixed_error : UniformLower → FixedError := by
  rintro ⟨_,r₀,h⟩
  exact ⟨r₀,fun r hr => h r 0 hr⟩

#print axioms Hierarchy.uniform_lower
#print axioms Hierarchy.fixed_error
end
end Hierarchy
