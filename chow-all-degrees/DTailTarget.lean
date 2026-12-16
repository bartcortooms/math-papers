import DPolyTarget

/-! A finite induction for the highest-degree tail. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def cut (t : ℕ) (H : Finset ι) (a : Finset ι → ℝ) (i : ι) (S : Finset ι) : ℝ :=
  if i ∈ H ∧ S.card = t ∧ Disjoint S H then a (insert i S) else 0

def diffCol (A : ι → Finset ι → ℝ) (z : Cube ι × Cube ι) (S : Finset ι) : ℝ :=
  ∑ i, A i S * (bit (z.1 i) - bit (z.2 i))

def crosses (R : ℕ) (A : ι → Finset ι → ℝ) : Prop :=
  ∃ (G : Finset (Cube ι × Cube ι)) (J : Cube ι × Cube ι → Finset ι),
    (Fintype.card (Cube ι):ℝ)^2 ≤ R * (G.card:ℝ) ∧
    ∀ z ∈ G, (J z).card ≤ R ∧
      (∑ S : Finset ι, if Disjoint S (J z) then (diffCol A z S)^2 else 0) ≤ (R:ℝ)

def cap (t : ℕ) (A w : ι → Finset ι → ℝ) : Prop :=
  (∀ i S, 0 ≤ w i S ∧ w i S ≤ (A i S)^2) ∧
  (∀ i S, S.card ≠ t → w i S = 0) ∧
  (∀ i, (∑ S, w i S) ≤ 1) ∧
  (∀ v : ι, (∑ i, ∑ S : Finset ι, if v ∈ S then w i S else 0) ≤ 1)

def Vector : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) (A : ι → Finset ι → ℝ)
    (J : Finset (Finset ι)) (G : Finset (Cube ι × Cube ι)), 2^30 ≤ R →
    (Fintype.card (Cube ι):ℝ)^2 ≤ 2*(R:ℝ)*G.card →
    (∀ z ∈ G, (∑ S ∈ J, (diffCol A z S)^2) ≤ (R:ℝ)) →
    (∑ i, min (∑ S ∈ J, (A i S)^2) (R:ℝ)) ≤ (R:ℝ)^4

/-- Cover all small subsets avoiding a small common head by a controlled
family of sets, each disjoint from the bad coordinates in half the samples. -/
def Cover : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] (t R : ℕ) (G : Finset α)
    (J : α → Finset ι), 1 ≤ t → 2^30 ≤ R → t ≤ R → G.Nonempty →
    (∀ z ∈ G, (J z).card ≤ R) →
    ∃ (H : Finset ι) (F : Finset (Finset ι)), H.card ≤ R^4 ∧ F.card ≤ R^(6*t) ∧
      (∀ S : Finset ι, S.card = t → Disjoint S H → ∃ I ∈ F, S ⊆ I) ∧
      ∀ I ∈ F, G.card ≤ 2 * (G.filter (fun z => Disjoint I (J z))).card

def Rect : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t R : ℕ) (A w : ι → Finset ι → ℝ),
    1 ≤ t → 2^30 ≤ R → t ≤ R → crosses R A → cap t A w →
    (∑ i, ∑ S, w i S) ≤ (R:ℝ)^(6*t+6)

/-- The top coefficients on a cut after taking two copies. -/
def Difference : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) (H : Finset ι) (p : Cube ι → ℝ),
    Poly (t+1) p → ∀ z : Cube ι × Cube ι,
      let q := fun y => p (mix H z.1 y) - p (mix H z.2 y)
      Poly t q ∧ ∀ S : Finset ι, diffCol (cut t H (mom p)) z S =
        if S.card = t then mom q S else 0

def Copies : Prop :=
  ∀ (t a : ℕ), 1 ≤ t → HeadAt t a →
  ∃ b : ℕ, b ≤ 100+3*a+t ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) (p : Cube ι → ℝ),
    1000 ≤ L → Poly (t+1) p → err L ≤ prob (fun x => |p x| ≤ 1) →
    2^30 ≤ 2^(b*L) ∧ t ≤ 2^(b*L) ∧ ∀ H : Finset ι, crosses (2^(b*L)) (cut t H (mom p))

/-- Degree-uniform control of the exponent for the highest-degree tail. -/
def TailBound : Prop :=
  ∀ t : ℕ, 0 < t → ∃ a : ℕ, a ≤ 2^((t+1000)^3) ∧ HeadAt t a

def Saturate : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) (a : Finset ι → ℝ) (M : ℝ),
    1 ≤ t → 1 ≤ M → (∀ H : Finset ι, ∀ w : ι → Finset ι → ℝ,
      cap t (cut t H a) w → (∑ i, ∑ S, w i S) ≤ M) →
    ∃ H : Finset ι, (H.card:ℝ) ≤ 2^(4*t+4) * M ∧
      (∑ S : Finset ι, if S.card = t+1 ∧ Disjoint S H then (a S)^2 else 0) ≤ 2^(4*t+4) * M

end
end Chow.Deg
