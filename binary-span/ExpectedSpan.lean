import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Public statements. Only Mathlib is imported. A set of indices denotes its
0/1 incidence vector. Every probability is a finite sum. -/
namespace SpanCheck
noncomputable section
open scoped Classical
open Finset Matrix

def independenceOrder (w : ℕ) (δ : ℝ) :=
  2 * (w + max w ⌈(Real.log (1/δ) / Real.log 2) / 2⌉₊)

/-- For each small set, the probability of seeing all ones is q to its size.
This standard characterization needs no tests by real-valued functions. -/
def independent {n : ℕ} (p : Finset (Fin n) → ℝ) (q : ℝ) (k : ℕ) :=
  ∀ s : Finset (Fin n), s.card ≤ k →
    (∑ x, if s ⊆ x then p x else 0) = q ^ s.card

def Hitting : Prop :=
  ∀ (n w : ℕ) (q δ r : ℝ) (A : Finset (Finset (Fin n)))
    (μ p : Finset (Fin n) → ℝ),
    1 ≤ w → 0 < q → q < 1 → 0 < δ → δ < 1 →
    (∀ a ∈ A, a.card ≤ w) → (∀ a ∈ A, 0 ≤ μ a) → (∑ a ∈ A, μ a) = 1 →
    (4096/q) * (Real.log (4*w/δ) / Real.log 2) ≤ r →
    (∀ s : Finset (Fin n), (∑ a ∈ A, if s ⊆ a then μ a else 0) ≤ (1/r)^s.card) →
    (∀ x, 0 ≤ p x) → independent p q (independenceOrder w δ) →
    (∑ x, if ∃ a ∈ A, a ⊆ x then 0 else p x) < δ

def QuestionOne : Prop :=
  ∀ (n w : ℕ) (q δ : ℝ) (A : Finset (Finset (Fin n))) (p : Finset (Fin n) → ℝ),
    1 ≤ w → 0 < q → q < 1 → 0 < δ → δ < 1 →
    (∀ a ∈ A, a.card ≤ w) → 2 ≤ A.card →
    ((12288/q) * (Real.log (w/δ) / Real.log 2))^w < (A.card : ℝ) →
    (∀ x, 0 ≤ p x) → independent p q (independenceOrder w δ) →
    ∃ D ⊆ A, ∃ C : Finset (Fin n), 2 ≤ D.card ∧
      (∀ i, i ∈ C ↔ ∀ a ∈ D, i ∈ a) ∧
      (∑ x, if ∃ a ∈ D, a \ C ⊆ x then 0 else p x) < δ

/-- Two comparison masks with complementary tie conventions.
The sixteenth power of the norm is written directly in matrix notation. -/
def Comparison : Prop :=
  ∀ (m n : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ) (X : Matrix (Fin m) (Fin n) ℝ),
    let cost := fun Y : Matrix (Fin m) (Fin n) ℝ => ((Y * Yᵀ)^8).trace
    cost (Matrix.of fun i j => if b j < a i then X i j else 0) ≤ 8^16 * cost X ∧
    cost (Matrix.of fun i j => if a i ≤ b j then X i j else 0) ≤ 8^16 * cost X

abbrev Score (N : ℕ) := Finset (Fin N) → ℝ
def increasing (op : ℝ → ℝ → ℝ) := ∀ a b c d, a ≤ c → b ≤ d → op a b ≤ op c d

variable {N k : ℕ}

def input (f : Score N) :=
  (∃ i : Fin N, ∀ x, f x = if i ∈ x then 1 else 0) ∨ (∃ c : ℝ, ∀ x, f x = c)

/-- A wire may read a constant, an input, or a previous gate within the
allowed depth. The same gate can be read any number of times. -/
def wire (G : Fin k → Score N) (time : Fin k → ℕ) (before depth : ℕ) (f : Score N) :=
  input f ∨ ∃ j, j.val < before ∧ time j ≤ depth ∧ f = G j

def Circuit (N k depth : ℕ) (f : Score N) :=
  ∃ (G : Fin k → Score N) (time : Fin k → ℕ),
    (∀ i : Fin k, 0 < time i ∧
      ∃ (a b : Score N) (op : ℝ → ℝ → ℝ), increasing op ∧
        wire G time i.val (time i - 1) a ∧ wire G time i.val (time i - 1) b ∧
        ∀ x, G i x = op (a x) (b x)) ∧
    wire G time k depth f

inductive Tree (N : ℕ)
  | constant (r : ℝ)
  | bit (i : Fin N)
  | branch (op : ℝ → ℝ → ℝ) (valid : increasing op) (left right : Tree N)

def Tree.leaves : Tree N → ℕ
  | .constant _ | .bit _ => 1
  | .branch _ _ l r => l.leaves + r.leaves

def Tree.score : Tree N → Score N
  | .constant c => fun _ => c
  | .bit i => fun x => if i ∈ x then 1 else 0
  | .branch op _ l r => fun x => op (l.score x) (r.score x)

def accepts (p f : Score N) (z : ℝ) := ∑ x, if z ≤ f x then p x else 0

def supported (p f : Score N) (y : ℝ) :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ ∀ x, 0 < p x → f x = y

def FormulaBounds (f : Score N) : Prop :=
  let t : ℕ := 2^(Nat.log 2 N - 21)
  ∃ p q, supported p f 1 ∧ supported q f 0 ∧
    ∀ (g : Score N) (z : ℝ),
      ((∃ k, Circuit N k (t/8) g) ∨ (∃ T : Tree N, T.leaves ≤ 2^(t/16) ∧ T.score = g)) →
      accepts p g z - accepts q g z ≤ (1/2:ℝ)^(t/4)

def GateBounds (f : Score N) : Prop :=
  let A : ℕ := 2^((Nat.log 2 N - 43)/2) / 256
  (∀ k depth, Circuit N k depth f → 2^(Nat.sqrt N / 2^31) < k) ∧
  ∃ p q, supported p f 1 ∧ supported q f 0 ∧
    ∀ k depth (g : Score N) (z : ℝ), Circuit N k depth g → k ≤ 2^A →
      accepts p g z ≤ (accepts q g z)^4 + 1/2^A

/-- The rows are in three binary blocks. The last two have the same size. -/
abbrev Column (h d : ℕ) := (Fin h → ZMod 2) × (Fin d → ZMod 2) × (Fin d → ZMod 2)

def predicate {h d : ℕ} (M : Fin N → Column h d) (v : Column h d) : Score N :=
  fun x => if v ∈ Submodule.span (ZMod 2) (M '' (x : Set (Fin N))) then 1 else 0

def ExactBounds (f : Score N) :=
  (∀ k depth (g : Score N) (z : ℝ), Circuit N k depth g →
    (∀ x, z ≤ g x ↔ f x = 1) → N < 2^25 * depth) ∧
  (∀ (T : Tree N) (z : ℝ), (∀ x, z ≤ T.score x ↔ f x = 1) →
    2^(N/2^26) < T.leaves)

def AtMatrix {h d : ℕ} (M : Fin N → Column h d) (v : Column h d) :=
  h + 2*d ≤ N ∧ v ≠ 0 ∧ FormulaBounds (predicate M v) ∧
  ExactBounds (predicate M v) ∧ GateBounds (predicate M v)

/-- The same matrix and target must satisfy every conclusion. -/
def Combined : Prop :=
  ∀ N : ℕ, 2^59 ≤ N → ∃ h d, ∃ M : Fin N → Column h d, ∃ v, AtMatrix M v

end
end SpanCheck
