import ExpectedWitness
import WChebDefs

namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ}

def mix (R : Finset ι) (z : Bits ι) (t : ℝ) (i : ι) : ℝ :=
  if i ∈ R then t + sign (z i)/2 else 1

def law (u : ι → ℝ) (v : Bits ι) : ℝ :=
  ∏ i, (1 + sign (v i) * u i)/2

def H (g : Fn ι) (x : Bits ι) (R : Finset ι) (z : Bits ι) (t : ℝ) : ℝ :=
  ∑ v, law (mix R z t) v * g (shift x v)

def ker (G : Grid W) (k : ℕ) (R : Finset ι) (z v : Bits ι) : ℝ :=
  ∑ s, G.wt k s * law (mix R z (G.node s)) v

def part (G : Grid W) (k : ℕ) (g : Fn ι) (x : Bits ι) (R : Finset ι) (z : Bits ι) : ℝ :=
  ∑ v, ker G k R z v * g (shift x v)

def B (G : Grid W) (k : ℕ) (δ : ℝ) (g : Fn ι) (x : Bits ι) : ℝ :=
  ∑ R, mask δ R * ∑ z, fair ι * (part G k g x R z)^2

def mon (R : Finset ι) (z : Bits ι) (t : ℝ) (U : Finset ι) : ℝ :=
  ∏ i ∈ U, mix R z t i

def cm (G : Grid W) (k : ℕ) (R : Finset ι) (z : Bits ι) (U : Finset ι) : ℝ :=
  ∑ s, G.wt k s * mon R z (G.node s) U

def aux (G : Grid W) (k : ℕ) (δ : ℝ) (g : Fn ι) (x : Bits ι) (A : Finset ι) : ℝ :=
  ∑ U : Finset ι, if A ⊆ U then hat g U * chi U x *
    (∑ s, G.wt k s * (1 - δ + δ * G.node s)^(U.card-A.card)) else 0

def hp (L k : ℕ) : ℕ := (L+k-1)/k

end
end Witness
