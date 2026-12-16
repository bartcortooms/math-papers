import PowerSpan
import AllLengths
import FormulaLengths
import IntersectingCode
import SelectorRestriction

/-! A common matrix for the formula, depth and shared-gate bounds.
The definition of the columns takes only the input length. -/
namespace SharpSpan.Joint
open Separation Dyadic

def size (N : ℕ) := 4096 * rounds N
def rows (N : ℕ) := 128 * rounds N
def checks (N : ℕ) := Encoder.length (size N)
def used (N : ℕ) := size N + (checks N * 2 + rows N * 2)

def layout (N : ℕ) : Selectors (rounds N) (checks N) ≃ Fin (used N) :=
  ((Equiv.refl _).sumCongr
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def columns (N : ℕ) (i : Fin N) : PinRows (Fin (checks N)) (Fin (rows N)) :=
  if h : i.val < used N then
    formulaCols (t := rounds N) (Encoder.code (size N)) ((layout N).symm ⟨i.val,h⟩)
  else 0

def target (N : ℕ) := pinTarget (Fin (checks N)) (Fin (rows N))

noncomputable def test (N : ℕ) := spanSignal (columns N) (target N)

variable {N : ℕ}

theorem joint_budget (hN : 2^25 ≤ N) :
    checks N ≤ 128*size N ∧ checks N + 2*rows N ≤ N ∧ used N ≤ N ∧ target N ≠ 0 := by
  obtain ⟨ht,hm,_⟩ := rounds_bounds hN
  have large : 4 ≤ size N := by unfold size; omega
  have len : checks N ≤ 128*size N := Encoder.length_bound large
  refine ⟨len,?_,?_,?_⟩
  · unfold rows; unfold size at len; omega
  · unfold used rows size; unfold size at len; omega
  · intro eq
    have pos : 0 < rows N := by unfold rows; omega
    have one := congrArg (fun z : PinRows (Fin (checks N)) (Fin (rows N)) =>
      z.2.2 ⟨0,pos⟩) eq
    exact one_ne_zero (show (1:ZMod 2) = 0 from one)

private theorem canonical (room : used N ≤ N) :
    columns N = padCols ((layout N).toEmbedding.trans (Fin.castLEEmb room))
      (formulaCols (t := rounds N) (Encoder.code (size N))) := by
  let e := (layout N).toEmbedding.trans (Fin.castLEEmb room)
  funext i
  by_cases hi : i.val < used N
  · let a := (layout N).symm ⟨i.val,hi⟩
    have id : e a = i := by
      apply Fin.ext
      change ((layout N) a).val = i.val
      rw [show (layout N) a = ⟨i.val,hi⟩ from (layout N).apply_symm_apply _]
    rw [columns,dif_pos hi,padCols]
    have ok := e.injective.extend_apply
      (formulaCols (t := rounds N) (Encoder.code (size N))) 0 a
    rw [id] at ok
    exact ok.symm
  · have no : ¬∃ a, e a = i := by
      rintro ⟨a,rfl⟩
      exact hi ((layout N) a).isLt
    rw [columns,dif_neg hi,padCols, Function.extend_apply' _ _ _ no]
    rfl

theorem formula (hN : 2^25 ≤ N) : Difficult (rounds N) (test N) := by
  obtain ⟨len,_,room,_⟩ := joint_budget hN
  have large : 4 ≤ size N := by have := rounds_bounds hN; unfold size; omega
  have h := formula_from_code hN (Encoder.code (size N)) (Encoder.intersecting large) len
  unfold test target
  rw [canonical room]
  exact h.2.2.2 _

theorem scale_fit (hN : 2^59 ≤ N) :
    dataBits (scale N) ≤ size N ∧ rowBits (scale N) ≤ rows N := by
  have m : dataBits (scale N) ≤ size N := by
    unfold dataBits scale size rounds
    rw [← pow_mul, ← pow_add,show (4096:ℕ) = 2^12 by decide, ← pow_add]
    have lg : 59 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
    exact pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨m,?_⟩
  let j := scale N
  have lo : j < 2^j := Nat.lt_two_pow_self
  have upper : 32 * (34+2*j)*4 ≤ 2^34 * 2^j := by omega
  have small : 32 * rowBits j ≤ dataBits j := by
    rw [rowBits,dataBits,← mul_assoc,← mul_assoc,pow_two,← mul_assoc]
    exact Nat.mul_le_mul_right _ upper
  change rowBits j ≤ 128 * rounds N
  change dataBits j ≤ 4096 * rounds N at m
  omega

def exponent (N : ℕ) := 2^(scale N)/256

theorem power (hN : 2^59 ≤ N) : FourthPower (exponent N) (test N) := by
  have hn : 2^25 ≤ N := by omega
  obtain ⟨_,_,room,_⟩ := joint_budget hn
  obtain ⟨hj,_,_⟩ := scale_bounds hN
  obtain ⟨hm,hd⟩ := scale_fit hN
  have large : 4 ≤ size N := by have := rounds_bounds hn; unfold size; omega
  let a := Fin.castLEEmb hm
  let d := Fin.castLEEmb hd
  let e := Fin.castLEEmb (row_le_data (scale N))
  let f := Fin.castLEEmb (show rows N ≤ size N by unfold rows size; omega)
  let C := Encoder.code (size N)
  have both := Selector.smaller a C (Encoder.intersecting large)
  have hL : 256 ≤ 2^(scale N) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  have count := Fintype.card_fin (dataBits (scale N))
  have hard := power_selector hL count (row_count count) _ e both
  unfold test target
  rw [canonical room]
  apply power_padded
  apply FourthPower.lift _ (Selector.legal (I := Fin (checks N)) a d)
  rw [← Selector.submatrix a d C e f (fun _ => rfl)] at hard
  exact hard

theorem circuit (hN : 2^59 ≤ N) {n : ℕ} (computation : Computes 2 n (test N)) :
    2^(Nat.sqrt N / 2^31) < n := by
  obtain ⟨hj,_,exp⟩ := scale_bounds hN
  have large : 256 ≤ 2^(scale N) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  have pos : 0 < exponent N := by unfold exponent; omega
  by_contra! h
  have small : n ≤ 2^exponent N := h.trans (pow_le_pow_right₀ (by decide) exp)
  obtain ⟨p,q,⟨hp,one,yes⟩,⟨hq,_,no⟩,bound⟩ := power hN
  have arg := bound n _ 1 computation small
  have a : prob p (fun x => 1 ≤ test N x) = 1 := by
    refine Eq.trans ?_ one
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : 0 < p x
    · exact if_pos (yes x h).ge
    · simp [le_antisymm (not_lt.mp h) (hp x)]
  have b : prob q (fun x => 1 ≤ test N x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : 0 < q x
    · simp [no x h]
    · simp [le_antisymm (not_lt.mp h) (hq x)]
  rw [a,b,zero_pow (by decide),zero_add,le_div_iff₀ (by positivity),one_mul] at arg
  exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) pos.ne').not_ge arg

theorem combined (hN : 2^59 ≤ N) :
    checks N + 2*rows N ≤ N ∧ used N ≤ N ∧ target N ≠ 0 ∧
    (∀ n, Computes 2 n (test N) → 2^(Nat.sqrt N / 2^31) < n) ∧
    FourthPower (exponent N) (test N) ∧ Difficult (rounds N) (test N) := by
  have hn : 2^25 ≤ N := by omega
  obtain ⟨_,a,b,c⟩ := joint_budget hn
  exact ⟨a,b,c,fun _ => circuit hN,power hN,formula hn⟩

#print axioms joint_budget
#print axioms power
#print axioms formula
#print axioms circuit
#print axioms combined
end SharpSpan.Joint
