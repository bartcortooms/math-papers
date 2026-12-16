import SharpAtomTarget
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Chow.Sharp
noncomputable section
open Finset Matrix
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

def central (B : Matrix ι (Fin d) ℤ) (L : ℕ) (y : Vec d) : Prop :=
  ∀ v : Row d, (eval y v)^2 ≤ 1024 * (L:ℝ) * energy (liftW B v)

def cubeRows (B : Matrix ι (Fin d) ℤ) (A : Finset (Vec d)) : Prop :=
  ∀ y ∈ A, ∃ x, view B x = y

def maximal (A : Finset (Vec d)) (H : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  detR H ≠ 0 ∧ (∀ i, H i ∈ A) ∧
  ∀ M : Matrix (Fin d) (Fin d) ℤ, (∀ i, M i ∈ A) → |detR M| ≤ |detR H|

def Complement : Prop :=
  ∀ (d : ℕ) (E A : Finset (Vec d)), E ⊆ A → spans A →
  ∃ (S : Finset (Vec d)) (H : Matrix (Fin d) (Fin d) ℤ) (T : Finset (Fin d)),
    E ⊆ S ∧ S ⊆ A ∧ maximal S H ∧ (∀ i ∉ T, H i ∈ E) ∧
    ∀ y ∈ E, ∀ j ∈ T, (Hᵀ.cramer y) j = 0

def PowerRows : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ) (B : Matrix ι (Fin d) ℤ)
    (S : Finset (Vec d)) (H : Matrix (Fin d) (Fin d) ℤ),
    1000 ≤ L → 1 ≤ d → d ≤ L → small B L → basisRows B → maximal S H →
    err L / 2 ≤ prob (fun x => view B x ∈ S) →
    vol (reals B) * (L:ℝ)^d ≤
      (2:ℝ)^(180*L) * (L:ℝ)^L * (detR H)^2

def projected (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (T : Finset (Fin d)) : Matrix ι (↥T) ℤ :=
  Matrix.of fun i t => Hᵀ.cramer (B i) t.val

def extendRows (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (P : Finset (Fin d)) : Matrix (ι ⊕ Fin d) (Fin d) ℤ :=
  Matrix.of fun i => Sum.elim B (fun j => if j ∈ P then H j else 0) i

def VolGrow : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ)
    (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ) (P : Finset (Fin d)),
    basisRows B → (∀ j ∈ P, central B L (H j)) →
    vol (reals (extendRows B H P)) ≤ (1 + 1024 * (L:ℝ))^P.card * vol (reals B)

def BasisWitness : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (P T : Finset (Fin d)) (S : Finset (ι ⊕ Fin d)),
    detR H ≠ 0 → Disjoint P T → S ∈ bases (extendRows B H P) →
    ∃ R ∈ bases (projected B H T), R.image Sum.inl ⊆ S

def SmallFamily : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ)
    (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (P T : Finset (Fin d)),
    1000 ≤ L → d ≤ L → small B L → detR H ≠ 0 → Disjoint P T →
    d ≤ P.card + T.card + 1 → err L / 2 ≤ zeroLaw (projected B H T) →
    (((bases (extendRows B H P)).filter (fun S => P.image Sum.inr ⊆ S)).card:ℝ)
        ≤ (2:ℝ)^(40*L)

def aug (Z : Matrix ι (Fin d) ℝ) (P : Finset (Fin d)) : Matrix (ι ⊕ Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Sum.elim (fun a => if j ∈ P then 0 else Z a j)
    (fun b => if j ∈ P ∧ b = j then 1 else 0) i

def AugDet : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    (Z : Matrix ι (Fin d) ℝ) (P : Finset (Fin d)) (S : Finset (ι ⊕ Fin d)),
    (∀ i j, |Z i j| ≤ 1) → S ∈ layers (ι ⊕ Fin d) (Fin d) →
    (stack (aug Z P) S).det ≠ 0 →
    P.image Sum.inr ⊆ S ∧ (stack (aug Z P) S).det^2 ≤ (d:ℝ)^(d-P.card)

def Cofactor : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ)
    (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (T : Finset (Fin d)),
    1000 ≤ L → d ≤ L → basisRows B → small B L → detR H ≠ 0 →
    (∀ i ∉ T, central B L (H i)) → (∀ i, ∃ x, view B x = H i) →
    err L / 2 ≤ zeroLaw (projected B H T) →
    ∀ (j : Fin d) (i : ι),
    (detR (H.updateRow j (B i)))^2 ≤ (2:ℝ)^(60*L) * (L:ℝ)^d * vol (reals B)

def Solve : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d L : ℕ)
    (B : Matrix ι (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℤ)
    (T : Finset (Fin d)) (u : Row d),
    1000 ≤ L → d ≤ L → basisRows B → small B L → detR H ≠ 0 →
    (∀ i ∉ T, central B L (H i)) → (∀ i, ∃ x, view B x = H i) →
    err L / 2 ≤ zeroLaw (projected B H T) →
    vol (reals B) * (L:ℝ)^d ≤
      (2:ℝ)^(180*L) * (L:ℝ)^L * (detR H)^2 →
    (∀ i, |eval (H i) u| ≤ (2:ℝ)^(20*L)) →
    energy (liftW B u) ≤ (2:ℝ)^(350*L) * (L:ℝ)^L

end
end Chow.Sharp
