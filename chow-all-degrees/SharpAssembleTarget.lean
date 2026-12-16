import SharpFrequency

namespace Chow.Sharp
noncomputable section
open Finset Matrix

variable {ι β : Type} [Fintype ι] [Fintype β]
def mass [DecidableEq ι] (z : Finset ι → ℝ) (B : Finset (Finset ι)) (i : ι) : ℝ :=
  (∑ S ∈ B, if i ∈ S then z S else 0) / ∑ S ∈ B, z S
def mult (smooth : Bool) (x : ℝ) : ℕ :=
  if smooth = true ∧ 1/2 < x then 2 else 1

/-- After squaring the sum, a weighted arithmetic–geometric mean inequality
suffices to assemble the estimates on individual bases. -/
def Assemble : Prop :=
  ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (B : Finset (Finset ι)) (z : Finset ι → ℝ) (smooth : Bool),
    B.Nonempty → B ⊆ layers ι β → (∀ S ∈ B, 0 < z S) →
    ∃ r : ι → ℕ, (smooth = true → ∀ i, 1 ≤ r i) ∧
      (∑ i, (mult smooth (mass z B i) - 1)) ≤ 2 * Fintype.card β ∧
      ∀ (α : Type) (A : Finset α) (f : ι → α → ℝ) (T : ℝ),
        0 ≤ T → (∀ i a, 0 ≤ f i a ∧ f i a ≤ 1) →
        (∀ S ∈ B, z S * (∏ i ∈ S, ((r i:ℝ)+1)) *
          (∑ a ∈ A, ∏ i ∈ S, (f i a)^(2*r i))^2 ≤ T) →
        (∑ S ∈ B, z S) * (∑ a ∈ A, ∏ i, (f i a)^(mult smooth (mass z B i)))^2 ≤
          (2:ℝ)^(4*Fintype.card β) * T

variable {d : ℕ}

def pmid [DecidableEq ι] (N : ℕ) (B : Matrix ι (Fin d) ℤ) (y : Vec d) : ℝ :=
  (∑ x : ι → Fin N, if (fun j => ∑ i, B i j * ((x i).val:ℤ)) = y
      then (1:ℝ) else 0) / (N:ℝ)^(Fintype.card ι)

def Fejer : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d N : ℕ) (B : Matrix ι (Fin d) ℤ)
    (y : Vec d) (K p : ℕ) (h : ι → ℕ),
    2 ≤ N → Even N → basisRows B → 0 < K → p = 64*N*K →
    (∀ i, h i = 1 ∨ h i = 2) → (∑ i, (h i - 1)) ≤ 2*d →
    (N:ℝ)^d * pmid N B y * (K:ℝ)^d ≤
      (2:ℝ)^(8*d) * ∑ a ∈ box d K, ∏ i, (phi N p (freq (B i) a))^(h i)

def Midpoint : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d N : ℕ) (B : Matrix ι (Fin d) ℤ)
    (y : Vec d), 2 ≤ N → Even N → d ≤ N^2 → N^2 ≤ 4*d →
    basisRows B → (∀ i j, |B i j| ≤ 1) →
    vol (reals B) * (N:ℝ)^(2*d) * (pmid N B y)^2 ≤ (2:ℝ)^(100*d)

end
end Chow.Sharp
