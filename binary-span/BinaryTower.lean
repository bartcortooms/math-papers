import Intersect
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log

/-! A deterministic quadratic tower with binary coordinates.
At each level c is outside the image of x ↦ x²+x. In the next
extension the coefficient of u in (x+yu)²+(x+yu) is y²+y.
Thus c·u works at the next level. -/
namespace SharpSpan.Encoder
open Finset

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def number (n : ℕ) : Bits n ≃ Fin (2^n) := finFunctionFinEquiv

structure Alphabet (n : ℕ) where
  K : Type
  [fieldK : Field K]
  encode : Bits n ≃+ K
  c : K
  double : ∀ x : K, x+x = 0
  defect : ∀ x : K, x^2 ≠ c + 1*x

attribute [instance] Alphabet.fieldK

def binary : Alphabet 1 where
  K := ZMod 2
  encode :=
    { toFun := fun x => x 0
      invFun := fun z _ => z
      left_inv := fun _ => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  c := 1
  double := by decide
  defect := by decide

variable {n : ℕ} (A : Alphabet n)

def join (x y : Bits n) : Bits (n+n) := fun i =>
  Sum.elim x y (finSumFinEquiv.symm i)

def nextEncode : Bits (n+n) ≃+ QuadraticAlgebra A.K A.c 1 where
  toFun x := ⟨A.encode (x ∘ Fin.castAdd n), A.encode (x ∘ Fin.natAdd n)⟩
  invFun z := join (A.encode.symm z.re) (A.encode.symm z.im)
  left_inv x := by
    simp only [AddEquiv.symm_apply_apply]
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    unfold join
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl
  right_inv z := by
    have fst (x y : Bits n) : join x y ∘ Fin.castAdd n = x := by
      funext i; simp [join]
    have snd (x y : Bits n) : join x y ∘ Fin.natAdd n = y := by
      funext i; simp only [Function.comp_apply,join,finSumFinEquiv_symm_apply_natAdd]; rfl
    simp [fst,snd]
  map_add' x y := by
    have add (f : Fin n → Fin (n+n)) : (x+y) ∘ f = x ∘ f + y ∘ f := rfl
    simp only [add, map_add]
    rfl

def extend : Alphabet (n+n) :=
  letI : Fact (∀ x : A.K, x^2 ≠ A.c + 1*x) := ⟨A.defect⟩
  { K := QuadraticAlgebra A.K A.c 1
    encode := nextEncode A
    c := ⟨0,A.c⟩
    double := by intro z; ext <;> simp [A.double]
    defect := by
      intro z eq
      apply A.defect z.im
      have h := congrArg QuadraticAlgebra.im eq
      simp only [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
        one_mul,
        mul_comm z.im z.re, A.double, zero_add] at h
      simpa only [one_mul, pow_two] using h }

def tower : (k : ℕ) → Alphabet (2^k)
  | 0 => binary
  | k+1 => (show (2:ℕ)^k+2^k = 2^(k+1) by rw [pow_succ, mul_two]) ▸ extend (tower k)

#print axioms tower
end SharpSpan.Encoder
