import Embedding
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
Numerical form of the all-length lower bound. We distinguish existence
without any code hypothesis from the construction with a supplied code.
-/
namespace SharpSpan
open Separation
noncomputable section

def scale (N : ℕ) := (Nat.log 2 N - 43)/2

theorem scale_bounds {N : ℕ} (hN : 2^59 ≤ N) :
    8 ≤ scale N ∧ 512*dataBits (scale N) ≤ N ∧
      Nat.sqrt N / 2^31 ≤ 2^(scale N)/256 := by
  have pos : N ≠ 0 := by omega
  have log : 59 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) pos).mpr hN
  refine ⟨by unfold scale; omega,?_,?_⟩
  · have eq : 512*dataBits (scale N) = 2^(43+2*scale N) := by
      rw [pow_add,mul_comm 2 (scale N),pow_mul,dataBits]
      ring
    rw [eq]
    exact (Nat.le_log_iff_pow_le (by decide) pos).mp (by unfold scale; omega)
  · have sm : Nat.sqrt N < 2^(23+scale N) := by
      rw [Nat.sqrt_lt',← pow_mul]
      exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
        (pow_le_pow_right₀ (by decide) (by unfold scale; omega))
    rw [pow_add] at sm
    omega

theorem row_le_data (j : ℕ) : rowBits j ≤ dataBits j := by
  have lo : j < 2^j := Nat.lt_two_pow_self
  have upper : (34+2*j)*4 ≤ 2^34 * 2^j := by omega
  rw [rowBits,dataBits,← mul_assoc,pow_two,← mul_assoc]
  exact Nat.mul_le_mul_right _ upper

/-- An unconditional lower bound on *every* sufficiently large input length.
Here the matrix is existential, with no assertion of a uniform algorithm. -/
theorem hard_all_lengths (N : ℕ) (hN : 2^59 ≤ N) :
    ∃ d ≤ N, ∃ (cols : Fin N → Fin d → ZMod 2) (u : Fin d → ZMod 2), u ≠ 0 ∧
      ∀ n, Computes 2 n (spanSignal cols u) → 2^(Nat.sqrt N / 2^31) < n := by
  obtain ⟨hj,hm,exp⟩ := scale_bounds hN
  have small : dataBits (scale N) ≤ N := by omega
  obtain ⟨cols,u,hu,hard⟩ := hard_span (scale N) hj
  let e := Fin.castLEEmb small
  refine ⟨_,(row_le_data _).trans small,padCols e cols,u,hu,?_⟩
  intro n circuit
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by decide) exp)
    (hard n (padded_circuit e cols u circuit))

abbrev CodeInputs (j h : ℕ) := PinIdx (Fin (dataBits j)) (Fin h) (Fin (rowBits j))

def codeCols {j h : ℕ}
    (C : (Fin (dataBits j) → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2)) :=
  pinCols C (seedRows C (Fin.castLEEmb (row_le_data j)))

/-- The budget includes both bits of every selector pair and all rows.
Every numbering of those inputs, with zeros elsewhere, works. -/
theorem hard_from_code {N h : ℕ} (hN : 2^59 ≤ N)
    (C : (Fin (dataBits (scale N)) → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (good : Intersecting C) (size : h ≤ 128*dataBits (scale N)) :
    h + 2*rowBits (scale N) ≤ N ∧
    Fintype.card (CodeInputs (scale N) h) ≤ N ∧
    pinTarget (Fin h) (Fin (rowBits (scale N))) ≠ 0 ∧
    ∀ (e : CodeInputs (scale N) h ↪ Fin N) n,
      Computes 2 n (spanSignal (padCols e (codeCols C))
        (pinTarget (Fin h) (Fin (rowBits (scale N))))) →
      2^(Nat.sqrt N / 2^31) < n := by
  obtain ⟨hj,hm,exp⟩ := scale_bounds hN
  have hd := row_le_data (scale N)
  have hL : 256 ≤ 2^(scale N) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  refine ⟨by omega,?_,?_,?_⟩
  · simp only [CodeInputs,PinIdx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    omega
  · have pos : 0 < rowBits (scale N) := by unfold rowBits; positivity
    intro he
    have eq := congrArg (fun z : PinRows (Fin h) (Fin (rowBits (scale N))) =>
      z.2.2 ⟨0,pos⟩) he
    exact one_ne_zero (show (1:ZMod 2) = 0 from eq)
  · intro e n circuit
    have m := Fintype.card_fin (dataBits (scale N))
    have hard := embedded_span hL m (row_count m) C (Fin.castLEEmb hd) good
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by decide) exp)
      (hard.binary hL (padded_circuit e _ _ circuit))

#print axioms hard_all_lengths
#print axioms hard_from_code

end
end SharpSpan
