import BinaryTower

/-! Block evaluation over the binary tower. Any two nonzero words
have a position where both output symbols are nonzero. -/
namespace SharpSpan.Encoder
open Finset Polynomial
open scoped Polynomial

def height (n : ℕ) := Nat.log 2 (Nat.log 2 n) + 1
def width (n : ℕ) := 2 ^ height n
def blocks (n : ℕ) := (n-1) / width n + 1
def count (n : ℕ) := 2 * blocks n

theorem parameters {n : ℕ} (hn : 4 ≤ n) :
    4 ≤ width n ∧ width n ≤ n ∧ n < 2 ^ width n ∧
    count n ≤ n ∧ n ≤ blocks n * width n ∧ count n * width n ≤ 4*n := by
  have lg : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have small : 2 ≤ height n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) lg)
  have lower : 4 ≤ width n := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) small
  have upper : width n ≤ n := Nat.pow_le_of_le_log (by omega)
    (show height n ≤ Nat.log 2 n from Nat.log_lt_self 2 (by omega))
  have space : n < 2 ^ width n :=
    Nat.lt_pow_of_log_lt (by decide) (Nat.lt_pow_succ_log_self (by decide) _)
  have lo : n ≤ blocks n * width n := by
    unfold blocks
    have := Nat.mod_lt (n-1) (show 0 < width n by omega)
    have := Nat.div_add_mod (n-1) (width n)
    rw [add_mul,one_mul,mul_comm _ (width n)]
    omega
  have hi : blocks n * width n ≤ 2*n := by
    unfold blocks
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (n-1) (width n)
    omega
  have := Nat.mul_le_mul_left (blocks n) lower
  unfold count
  rw [mul_assoc]
  omega

variable {n : ℕ}

def alphabet (n : ℕ) : Alphabet (width n) := tower (height n)

attribute [local irreducible] alphabet

def chunks (x : Bits n) (j : Fin (blocks n)) : Bits (width n) := fun i =>
  if h : j.val * width n + i.val < n then x ⟨_,h⟩ else 0

def point (n : ℕ) (i : Fin (count n)) : (alphabet n).K :=
  (alphabet n).encode ((number (width n)).symm (Fin.ofNat (2^width n) i.val))

def evalBlock (x : Bits n) (i : Fin (count n)) : Bits (width n) :=
  (alphabet n).encode.symm (∑ j : Fin (blocks n),
    (alphabet n).encode (chunks x j) * point n i ^ j.val)

theorem evalBlock_add (x y : Bits n) (i : Fin (count n)) :
    evalBlock (x+y) i = evalBlock x i + evalBlock y i := by
  have eq (j : Fin (blocks n)) : chunks (x+y) j = chunks x j + chunks y j := by
    funext k
    simp only [chunks, Pi.add_apply]
    split <;> simp
  simp only [evalBlock,eq,map_add,add_mul,sum_add_distrib]

private theorem point_inj (hn : 4 ≤ n) : Function.Injective (point n) := by
  have hs := parameters hn
  intro i j eq
  have h := (number (width n)).symm.injective ((alphabet n).encode.injective eq)
  apply Fin.ext
  have same : i.val % (2^width n) = j.val % (2^width n) := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt (show i.val < 2^width n by omega),
    Nat.mod_eq_of_lt (show j.val < 2^width n by omega)] at same

private noncomputable def poly (x : Bits n) : (alphabet n).K[X] :=
  ∑ j : Fin (blocks n), C ((alphabet n).encode (chunks x j)) * X ^ j.val

private theorem poly_ne (hn : 4 ≤ n) {x : Bits n} (hx : x ≠ 0) : poly x ≠ 0 := by
  intro eq
  apply hx
  have hs := parameters hn
  have hw : width n > 0 := by omega
  have zero (j : Fin (blocks n)) : chunks x j = 0 := by
    have co := congrArg (fun p : (alphabet n).K[X] => p.coeff j.val) eq
    simp only [poly, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero] at co
    simpa using co
  funext i
  have hj : i.val / width n < blocks n := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  let j : Fin (blocks n) := ⟨_,hj⟩
  let k : Fin (width n) := ⟨_,Nat.mod_lt i.val hw⟩
  have decomp : j.val * width n + k.val = i.val := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have z := congrFun (zero j) k
  simpa [chunks,decomp,i.isLt] using z

private theorem degree (x : Bits n) : (poly x).natDegree ≤ blocks n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem evaluate (x : Bits n) (i : Fin (count n)) :
    (poly x).eval (point n i) = (alphabet n).encode (evalBlock x i) := by
  simp [poly,evalBlock,eval_finset_sum]

theorem common_symbol (hn : 4 ≤ n) (x : Bits n) (hx : x ≠ 0) (y : Bits n) (hy : y ≠ 0) :
    ∃ i, evalBlock x i ≠ 0 ∧ evalBlock y i ≠ 0 := by
  by_contra h
  apply mul_ne_zero (poly_ne hn hx) (poly_ne hn hy)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (point_inj hn) ?_ ?_
  · intro i
    rw [eval_mul,evaluate,evaluate]
    by_cases hz : evalBlock x i = 0
    · simp [hz]
    · have he : evalBlock y i = 0 := by_contra fun h' => h ⟨i,hz,h'⟩
      simp [he]
  · rw [Fintype.card_fin,natDegree_mul (poly_ne hn hx) (poly_ne hn hy)]
    have := degree x
    have := degree y
    have pos : 0 < blocks n := Nat.succ_pos _
    unfold count
    omega

#print axioms common_symbol
end SharpSpan.Encoder
