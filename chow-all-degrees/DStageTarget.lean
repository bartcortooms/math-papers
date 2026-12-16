import DRowsTarget

/-! Conditional scores. All polynomials live on the same cube.
The zero set of the current weight encodes discarded assignments. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def high (p w : Cube ι → ℝ) : ℝ :=
  avg (fun x => if 1 ≤ |p x| then w x else 0)

structure Basic (d t B : ℕ) (H : Finset ι) (p w q r : Cube ι → ℝ) : Prop where
  size : H.card ≤ B
  weights : wt w
  main : Poly d q
  tail : TailDeg t H q
  remainder : Poly d r
  bound : ms r ≤ (2:ℝ)^B
  valid : ∀ x, w x ≠ 0 → p x = q x + r x

structure Stage (d t B : ℕ) (H : Finset ι) (p w q r : Cube ι → ℝ) : Prop
    extends Basic d t B H p w q r where
  mass : err B ≤ high p w

structure Tuned (d t B D : ℕ) (H : Finset ι) (S : Finset (Cube ι)) (p w q r : Cube ι → ℝ) : Prop
    extends Basic d t B H p w q r where
  mass : err (4*D) ≤ high p w
  small : ∀ x ∈ S, err (D+1) ≤ prob (fun y => |q (mix H x y) + r (mix H x y)| ≤ 1)

/-- The chosen monomials suffice for all leading conditional coefficients. -/
structure Generates (d t : ℕ) (H : Finset ι) (F : Finset (Finset ι)) (q : Cube ι → ℝ) : Prop where
  subset : F ⊆ monos H (d-t)
  top : ∀ M : Finset ι, (M \ H).card = t → mom q M ≠ 0 → M ∩ H ∈ F

def Tune : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d t B D : ℕ) (H : Finset ι)
    (F : Finset (Finset ι)) (p w q r : Cube ι → ℝ) (P : Cube ι → Prop)
    (S : Finset (Cube ι)),
    1000 ≤ B → B+3 ≤ D → Stage d t B H p w q r → Generates d t H F q →
    (∀ x ∈ S, err D ≤ cond H w x) →
    avg (fun x => w x - mask w P x) ≤ err (4*D+4) →
    ∃ p' q' r' : Cube ι → ℝ, (∀ x, sgn (p' x) = sgn (p x)) ∧
      Tuned d t B D H S p' (mask w P) q' r' ∧ Generates d t H F q'

def Promote : Prop :=
  ∀ d t : ℕ, 2 ≤ t → t ≤ d → ∃ a ≥ 1, a ≤ 3000 * 2^((d+1000)^3) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B D : ℕ)
    (H : Finset ι) (F : Finset (Finset ι)) (p w q r : Cube ι → ℝ)
    (P : Cube ι → Prop) (Y : Frame H F w D P),
    1000 ≤ B → B+3 ≤ D → Tuned d t B D H Y.S p (mask w P) q r →
    Generates d t H F q →
    ∃ (K : Finset ι) (q' r' : Cube ι → ℝ),
      H ⊆ K ∧ TailDeg t H q' ∧ Stage d (t-1) (2^(a*D)) K p (mask w P) q' r'

def Terminal : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ a ≥ 1, a ≤ (2*d+1)*4+1 ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B D : ℕ)
    (H : Finset ι) (F : Finset (Finset ι)) (p w q r : Cube ι → ℝ)
    (P : Cube ι → Prop) (Y : Frame H F w D P),
    1000 ≤ B → B+3 ≤ D → Tuned d 1 B D H Y.S p (mask w P) q r →
    Generates d 1 H F q →
    Test d p (mask w P) (expcost a B D)

def Initialize : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ a ≥ 10, a ≤ 3000 * 2^((d+1000)^3) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j U : ℕ) (p w : Cube ι → ℝ),
    2^(a*(j+1)) ≤ U → Poly d p → wt w → budget (j+1) ≤ avg w →
    ∃ (H : Finset ι) (p' q r : Cube ι → ℝ), (∀ x, sgn (p' x) = sgn (p x)) ∧
      Stage d (d-1) U H p' w q r

end
end Chow.Deg
