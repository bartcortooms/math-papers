import ExpectedWitness
import ExpectedCommute

/-! Common definitions for the exact-matching circuit transfer. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι]

def Q (ι : Type) [Fintype ι] : Fn ι := fun _ => fair ι

def harm (n : ℕ) : ℝ := ∑ i ∈ range n, (1:ℝ) / ((i : ℝ) + 1)

def diffBound (W k a b : ℕ) : ℝ :=
  2^a * (2 * harm (2*W) / k)^(a+b) * ((a+b).factorial : ℝ)

structure Smooth (W k : ℕ) (φ : ℤ → ℝ) : Prop where
  plateau : ∀ j : ℕ, j ≤ k → φ j = 1
  vanish : ∀ j : ℕ, 2*k < j → φ j = 0
  bounded : ∀ j : ℕ, |φ j| ≤ 1
  deriv : ∀ a b : ℕ, a+b ≤ 2*W → ∀ j : ℕ,
    |PathShift.mixed φ a b j| ≤ diffBound W k a b

def corr (T g : Fn ι) (S : Finset ι) : ℝ := ∑ x, T x * g x * chi S x

def coeff (T g : Fn ι) (J : ℕ) (S : Finset ι) : ℝ :=
  if S.card ≤ J then corr T g S else 0

def K (φ : ℤ → ℝ) (T g : Fn ι) : Fn ι :=
  fun x => ∑ S : Finset ι, φ S.card * corr T g S * chi S x

def Y (φ : ℤ → ℝ) (c : Finset ι → ℝ) (b : ℕ) (A : Finset ι) : Fn ι :=
  fun x => ∑ S : Finset ι, if A ⊆ S then c S * chi S x *
    PathShift.mixed φ A.card b S.card else 0

def gap (φ : ℤ → ℝ) (R T F g : Fn ι) : ℝ :=
  ∑ x, R x * F x * K φ T g x

def comm [Fintype I] (φ : ℤ → ℝ) (R T g : Fn ι) (pick p : I → Fn ι) : ℝ :=
  ∑ i, ∑ x, R x * pick i x *
    (K φ T (fun y => p i y * g y) x - p i x * K φ T g x)

end
end CircuitTransfer
