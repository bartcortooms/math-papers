import ExpectedHeat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

/-! §8. Independent-copy formulation of the real product energy theorem.
The argument uses only the law of observations made by four selectors per
coordinate. The inputs are the abstract averages in Coordinates, for finitely
many factors with scalar or real inner product space values. Product.md explains
how to interpret them on ordinary product measures. That identification is
outside the Lean proof. For the public statements start at Coordinates below. -/
namespace HeatCube.Replicas
open Finset
noncomputable section

variable {Ω : Type*} {n m : ℕ}

/-- §8, product extension of Theorem 1. A real observation evaluated on a sample array and a selector. -/
abbrev ArrayFn (Ω : Type*) (n : ℕ) := Ω → Point n → ℝ

/-- An expectation, used only on its domain of integrable variables.
Linear extensions off the domain can be arbitrary. -/
structure Law (Ω : Type*) where
  avg : (Ω → ℝ) →ₗ[ℝ] ℝ
  dom : Submodule ℝ (Ω → ℝ)
  pos : ∀ u ∈ dom, (∀ x, 0 ≤ u x) → 0 ≤ avg u

/-- §8, product extension of Theorem 1. A linear space of observations, used at exponents p, 2 and the dual exponent. -/
abbrev Obs (Ω : Type*) (n : ℕ) := Submodule ℝ (ArrayFn Ω n)

/-- §8, product extension of Theorem 1. Average the scalar pairing over selectors and samples. -/
def dot (L : Law Ω) (f g : ArrayFn Ω n) : ℝ :=
  L.avg (fun a => mean (fun x => f a x * g a x))

/-- §8, product extension of Theorem 1. The generating polynomial counts occupied blocks of two bits. -/
def levelPair (L : Law Ω) (B : Fin n → Fin m) (f g : ArrayFn Ω n) (z : ℝ) : ℝ :=
  L.avg (fun a => ∑ S : Finset (Fin n),
    (coeff (f a) S * coeff (g a) S) * z ^ (S.image B).card)

/-- An observation algebra at three exponents, on independent sample arrays.
The only sampling identity is the two-observation covariance in 'replica'.
Its factor is the probability of retaining a sample, including coincidences.
The operators part i are the order-i Hoeffding projections. -/
structure Model (Ω : Type*) (n m : ℕ) (p : ℝ) where
  law : Law Ω
  block : Fin n → Fin m
  size : ∀ S : Finset (Fin n), S.card ≤ 2*(S.image block).card
  P : Obs Ω n
  H : Obs Ω n
  Q : Obs Ω n
  part : ℕ → ArrayFn Ω n → ArrayFn Ω n
  split : ∀ f ∈ H, ∀ a x, (∑ i ∈ range (m+1), part i f a x) = f a x
  stable : ∀ f ∈ H, ∀ i ≤ m, part i f ∈ H
  orth : ∀ f ∈ H, ∀ i ≤ m, ∀ j ≤ m, i ≠ j → dot law (part i f) (part j f) = 0
  half : ∀ f ∈ P, (fun a x => signedPower (p/2) (f a x)) ∈ H
  dual : ∀ g ∈ H, (fun a x => signedPower (2-2/p) (g a x)) ∈ Q
  pq : ∀ f ∈ P, ∀ g ∈ Q, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  hh : ∀ f ∈ H, ∀ g ∈ H, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  degree : ∀ g ∈ H, ∀ i ≤ m, ∀ a (S : Finset (Fin n)), i < (S.image block).card → coeff (part i g a) S = 0
  replica : ∀ f g, (f ∈ P ∧ g ∈ Q) ∨ (f ∈ H ∧ g ∈ H) → ∀ z : ℝ,
    levelPair law block f g z =
      ∑ i ∈ range (m+1), dot law (part i f) g * (1/4 + 3/4*z)^i

variable {p : ℝ}

/-- §8, product extension of Theorem 1. All components of orders below d vanish. -/
def tailAt (M : Model Ω n m p) (d : ℕ) (f : ArrayFn Ω n) : Prop :=
  ∀ i < d, M.part i f = 0

/-- §8, product extension of Theorem 1. The Dirichlet form summed by order. -/
def energyAt (M : Model Ω n m p) (F : ArrayFn Ω n) : ℝ :=
  ∑ i ∈ range (m+1), (i:ℝ) * dot M.law (M.part i F) F

/-- §8, product extension of Theorem 1. Analogue of (3) for the observation model. -/
def ProductEnergyBound : Prop :=
  ∀ (Ω : Type*) (n m d : ℕ) (p : ℝ) (M : Model Ω n m p) (f : ArrayFn Ω n),
    1 ≤ d → 2 ≤ p → f ∈ M.P → tailAt M d f →
    (d:ℝ) / (262144*((Nat.log 2 d : ℝ)+1)^2) * M.law.avg (fun a => moment p (f a)) ≤
      energyAt M (fun a x => signedPower (p/2) (f a x))

end
end HeatCube.Replicas

/-! Product laws described using copies. Each coordinate has four slots
indexed by its two selector bits. An observable is evaluated on the chosen
slots. A centered S-component only uses S, and integrates to zero against a
test on a selection missing any one of these slots. -/
namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω : Type*} {n m : ℕ} {p : ℝ}

/-- §8, product extension of Theorem 1. Intermediate interface using mutually annihilating subset projections. -/
structure Independent (Ω : Type*) (n m : ℕ) (p : ℝ) where
  law : Law Ω
  block : Fin n → Fin m
  two : ∀ i, (univ.filter (fun j => block j = i)).card = 2
  P : Obs Ω n
  H : Obs Ω n
  Q : Obs Ω n
  incl : P ≤ H
  proj : Finset (Fin m) → ArrayFn Ω n →ₗ[ℝ] ArrayFn Ω n
  stable : ∀ f ∈ H, ∀ S, proj S f ∈ H
  stableP : ∀ f ∈ P, ∀ S, proj S f ∈ P
  decompose : ∀ f ∈ H, (∑ S, proj S f) = f
  project : ∀ f ∈ H, ∀ S T, proj S (proj T f) = if S = T then proj T f else 0
  half : ∀ f ∈ P, (fun a x => signedPower (p/2) (f a x)) ∈ H
  dual : ∀ g ∈ H, (fun a x => signedPower (2-2/p) (g a x)) ∈ Q
  pq : ∀ f ∈ P, ∀ g ∈ Q, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  hh : ∀ f ∈ H, ∀ g ∈ H, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  depends : ∀ f ∈ H, ∀ S a x y, (∀ i, block i ∈ S → x i = y i) → proj S f a x = proj S f a y
  center : ∀ f g, (f ∈ P ∧ g ∈ Q) ∨ (f ∈ H ∧ g ∈ H) → ∀ S (x y : Point n) i,
    block i ∈ S → x i ≠ y i → law.avg (fun a => proj S f a x * g a y) = 0

/-- §8, product extension of Theorem 1. The p-th moment over selectors and samples. -/
def eMoment (L : Law Ω) (p : ℝ) (f : ArrayFn Ω n) := L.avg (fun a => moment p (f a))

/-- §8, product extension of Theorem 1. The tail condition in terms of subset projections. -/
def Independent.tail (A : Independent Ω n m p) (d : ℕ) (f : ArrayFn Ω n) :=
  ∀ S, S.card < d → A.proj S f = 0

/-- §8, product extension of Theorem 1. Weight each component by its order. -/
def Independent.gen (A : Independent Ω n m p) (f : ArrayFn Ω n) : ArrayFn Ω n :=
  ∑ S, (S.card:ℝ) • A.proj S f

/-- §8, product extension of Theorem 1. Heat multiplier in the projected decomposition. -/
def Independent.flow (A : Independent Ω n m p) (t : ℝ) (f : ArrayFn Ω n) : ArrayFn Ω n :=
  ∑ S, Real.exp (-t*S.card) • A.proj S f

/-- §8, product extension of Theorem 1. Energy coefficient in the analogue of (3). -/
def eRate (d : ℕ) := (d:ℝ) / (262144*((Nat.log 2 d : ℝ)+1)^2)

/-- §8, product extension of Theorem 1. Scalar estimates (1)–(3) with the product rate. -/
def ProductBound : Prop :=
  ∀ (Ω : Type*) (n m d : ℕ) (p t : ℝ) (A : Independent Ω n m p) (f : ArrayFn Ω n),
    1 ≤ d → 2 ≤ p → 0 ≤ t → f ∈ A.P → A.tail d f →
    let F := fun a x => signedPower (p/2) (f a x)
    let c := 4 * (p-1) / p^2 * eRate d
    eRate d * eMoment A.law p f ≤ dot A.law (A.gen F) F ∧
    c * eMoment A.law p f ≤ dot A.law (A.gen f) (fun a x => signedPower (p-1) (f a x)) ∧
    c * eMoment A.law p f ^ (1/p) ≤ eMoment A.law p (A.gen f) ^ (1/p) ∧
    eMoment A.law p (A.flow t f) ≤ Real.exp (-(p*c)*t) * eMoment A.law p f
end
end HeatCube.Replicas

namespace HeatCube.Replicas
open scoped RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- §8, product extension of Theorem 1. Observations taking values in an inner product space. -/
abbrev VectorObs (Ω : Type*) (n : ℕ) (E : Type*) := Ω → Point n → E

/-- §8, product extension of Theorem 1. Test the observation against a fixed vector. -/
def scalar (w : E) (u : VectorObs Ω n E) : ArrayFn Ω n := fun a x => ⟪w,u a x⟫

/-- §8, product extension of Theorem 1. Expected p-th power of the norm. -/
def vm (L : Law Ω) (p : ℝ) (u : VectorObs Ω n E) :=
  L.avg (fun a => mean (fun x => ‖u a x‖ ^ p))

/-- §8, product extension of Theorem 1. Project the observation to a finite-dimensional subspace. -/
def cut (K : Submodule ℝ E) [FiniteDimensional ℝ K] (u : VectorObs Ω n E) :
    VectorObs Ω n K := fun a x => K.orthogonalProjection (u a x)

/-- Integrability and approximation of the p-moment by finite-dimensional
projections. This is the only strong-measurability input used below. -/
structure Regular (L : Law Ω) (p : ℝ) (u : VectorObs Ω n E) : Prop where
  dom : (fun a => mean (fun x => ‖u a x‖ ^ p)) ∈ L.dom
  coord : ∀ w, (fun a => moment p (scalar w u a)) ∈ L.dom
  finite : ∀ K : Submodule ℝ E, ∀ [FiniteDimensional ℝ K],
    (fun a => mean (fun x => ‖cut K u a x‖ ^ p)) ∈ L.dom
  approx : ∀ r < vm L p u, ∃ (K : Submodule ℝ E) (_ : FiniteDimensional ℝ K),
    r < vm L p (cut K u)

/-- G and V are the generator and heat output, specified weakly by all
scalar projections. Equalities of scalar moments suffice, so the choice of
versions on null sets need not commute with the projections. -/
def ProductHilbertBound : Prop :=
  ∀ (Ω E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n m d : ℕ) (p t : ℝ) (A : Independent Ω n m p) (F G V : VectorObs Ω n E),
    1 ≤ d → 2 ≤ p → 0 ≤ t →
    Regular A.law p F → Regular A.law p G → Regular A.law p V →
    (∀ w, scalar w F ∈ A.P ∧ A.tail d (scalar w F)) →
    (∀ w, eMoment A.law p (scalar w G) = eMoment A.law p (A.gen (scalar w F))) →
    (∀ w, eMoment A.law p (scalar w V) = eMoment A.law p (A.flow t (scalar w F))) →
    let c := 4 * (p-1) / p^2 * eRate d
    c * vm A.law p F ^ (1/p) ≤ vm A.law p G ^ (1/p) ∧
    vm A.law p V ≤ Real.exp (-(p*c)*t) * vm A.law p F

end
end HeatCube.Replicas

/-! Coordinate formulation without any projection or spectral hypotheses.
The law is that of an array with four independent copies per coordinate.
'keep S' integrates out all coordinates outside S. The fresh-slot identity
is Fubini with one independent sample integrated first. -/
namespace HeatCube.Replicas
open Finset
noncomputable section

/-- §8, product extension of Theorem 1. Primitive averaging data. The last field integrates one fresh slot first. -/
structure Coordinates (Ω : Type*) (n m : ℕ) (p : ℝ) where
  law : Law Ω
  block : Fin n → Fin m
  two : ∀ i, (univ.filter (fun j => block j = i)).card = 2
  P : Obs Ω n
  H : Obs Ω n
  Q : Obs Ω n
  incl : P ≤ H
  half : ∀ f ∈ P, (fun a x => signedPower (p/2) (f a x)) ∈ H
  dual : ∀ g ∈ H, (fun a x => signedPower (2-2/p) (g a x)) ∈ Q
  pq : ∀ f ∈ P, ∀ g ∈ Q, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  hh : ∀ f ∈ H, ∀ g ∈ H, ∀ x y, (fun a => f a x * g a y) ∈ law.dom
  keep : Finset (Fin m) → ArrayFn Ω n →ₗ[ℝ] ArrayFn Ω n
  stable : ∀ f ∈ H, ∀ S, keep S f ∈ H
  stableP : ∀ f ∈ P, ∀ S, keep S f ∈ P
  full : ∀ f ∈ H, keep univ f = f
  fubini : ∀ f ∈ H, ∀ S T, keep S (keep T f) = keep (S ∩ T) f
  depends : ∀ f ∈ H, ∀ S a x y, (∀ i, block i ∈ S → x i = y i) → keep S f a x = keep S f a y
  fresh : ∀ f g, (f ∈ P ∧ g ∈ Q) ∨ (f ∈ H ∧ g ∈ H) → ∀ (x y : Point n) i, x i ≠ y i →
    law.avg (fun a => f a x * g a y) =
      law.avg (fun a => keep (univ.erase (block i)) f a x * g a y)

variable {Ω : Type*} {n m : ℕ} {p : ℝ}

/-- §8, product extension of Theorem 1. Retaining fewer than d coordinates gives zero. -/
def Coordinates.tail (C : Coordinates Ω n m p) (d : ℕ) (f : ArrayFn Ω n) :=
  ∀ S, S.card < d → C.keep S f = 0

/-- §8, product extension of Theorem 1. Sum the differences from single-coordinate averages. -/
def Coordinates.gen (C : Coordinates Ω n m p) (f : ArrayFn Ω n) :=
  ∑ i, (f - C.keep (univ.erase i) f)

/-- §8, product extension of Theorem 1. Retain each coordinate independently with probability exp(−t). -/
def Coordinates.flow (C : Coordinates Ω n m p) (t : ℝ) (f : ArrayFn Ω n) :=
  ∑ S, (Real.exp (-t) ^ S.card * (1-Real.exp (-t)) ^ Sᶜ.card) • C.keep S f

/-- §8, product extension of Theorem 1. Scalar resampling estimates (1)–(3) under the coordinate axioms. -/
def CoordinateBound : Prop :=
  ∀ (Ω : Type*) (n m d : ℕ) (p t : ℝ) (C : Coordinates Ω n m p) (f : ArrayFn Ω n),
    1 ≤ d → 2 ≤ p → 0 ≤ t → f ∈ C.P → C.tail d f →
    let F := fun a x => signedPower (p/2) (f a x)
    let c := 4 * (p-1) / p^2 * eRate d
    eRate d * eMoment C.law p f ≤ dot C.law (C.gen F) F ∧
    c * eMoment C.law p f ≤ dot C.law (C.gen f) (fun a x => signedPower (p-1) (f a x)) ∧
    c * eMoment C.law p f ^ (1/p) ≤ eMoment C.law p (C.gen f) ^ (1/p) ∧
    eMoment C.law p (C.flow t f) ≤ Real.exp (-(p*c)*t) * eMoment C.law p f

/-- §8, product extension of Theorem 1. Hilbert estimates (2) under the coordinate and approximation axioms. -/
def CoordinateHilbertBound : Prop :=
  ∀ (Ω E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n m d : ℕ) (p t : ℝ) (C : Coordinates Ω n m p) (F G V : VectorObs Ω n E),
    1 ≤ d → 2 ≤ p → 0 ≤ t →
    Regular C.law p F → Regular C.law p G → Regular C.law p V →
    (∀ w, scalar w F ∈ C.P ∧ C.tail d (scalar w F)) →
    (∀ w, eMoment C.law p (scalar w G) = eMoment C.law p (C.gen (scalar w F))) →
    (∀ w, eMoment C.law p (scalar w V) = eMoment C.law p (C.flow t (scalar w F))) →
    let c := 4 * (p-1) / p^2 * eRate d
    c * vm C.law p F ^ (1/p) ≤ vm C.law p G ^ (1/p) ∧
    vm C.law p V ≤ Real.exp (-(p*c)*t) * vm C.law p F

end
end HeatCube.Replicas
