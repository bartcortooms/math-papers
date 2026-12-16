import BinaryGreedy
import EvaluationCode

/-! The two evaluation steps each expand by at most four. The
final greedy block expands by eight. No code data are arguments. -/
namespace SharpSpan.Encoder

def length (m : ℕ) := count m * (count (width m) * (8 * width (width m)))

def address (m : ℕ) : Fin (count m) × Fin (count (width m)) ×
    Fin (8 * width (width m)) ≃ Fin (length m) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

variable {m : ℕ}

def encode (x : Bits m) : Bits (length m) := fun i =>
  let pos := (address m).symm i
  lastBlock _ (evalBlock (evalBlock x pos.1) pos.2.1) pos.2.2

theorem encode_add (x y : Bits m) : encode (x+y) = encode x + encode y := by
  funext i
  simp only [encode,evalBlock_add,lastBlock,dot_add,Pi.add_apply]

def code (m : ℕ) : Bits m →ₗ[ZMod 2] Bits (length m) where
  toFun := encode
  map_add' := encode_add
  map_smul' c x := by
    have zero : encode (0 : Bits m) = 0 := by
      have := encode_add (0 : Bits m) 0
      rw [add_zero] at this
      exact (add_eq_left.mp this.symm)
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl <;> simp [zero]

theorem length_bound (hm : 4 ≤ m) : length m ≤ 128*m := by
  have ⟨hw,_,_,_,_,h⟩ := parameters hm
  have ⟨_,_,_,_,_,g⟩ := parameters hw
  calc
    length m = 8 * (count m * (count (width m) * width (width m))) := by unfold length; ring
    _ ≤ 8 * (count m * (4 * width m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)
    _ = 32 * (count m * width m) := by ring
    _ ≤ 32 * (4*m) := Nat.mul_le_mul_left _ h
    _ = 128*m := by ring

theorem intersecting (hm : 4 ≤ m) : Intersecting (code m) := by
  intro x hx y hy
  have hw := (parameters hm).1
  have hb := (parameters hw).1
  obtain ⟨i,hi,hi'⟩ := common_symbol hm x hx y hy
  obtain ⟨j,hj,hj'⟩ := common_symbol hw _ hi _ hi'
  obtain ⟨k,hk,hk'⟩ := last_common (by omega) _ hj _ hj'
  refine ⟨address m (i,j,k),?_⟩
  change encode x _ ≠ 0 ∧ encode y _ ≠ 0
  simp only [encode,Equiv.symm_apply_apply]
  exact ⟨hk,hk'⟩

#print axioms length_bound
#print axioms intersecting
end SharpSpan.Encoder
