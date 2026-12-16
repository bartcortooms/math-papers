import ChowBase

/-! Interfaces between independent parts of the finite proof. -/
namespace Chow
noncomputable section
open Finset
def Counting : Prop :=
  ∀ (d : ℕ) (S : Finset (Vec d)), spans S →
  ∃ H : Matrix (Fin d) (Fin d) ℤ, (∀ i, H i ∈ S) ∧ detR H ≠ 0 ∧
     (S.card : ℝ) ≤ 3^d * |detR H|

def Clip : Prop :=
  ∀ (d : ℕ) (S : Finset (Vec d)) (v : Row d) (K : ℝ), spans S → 0 < K →
    ∃ (u : Row d) (A : Finset (Vec d)), spans A ∧ A ⊆ S ∧
    (∀ y ∈ S, |eval y v| ≤ K → y ∈ A) ∧
    (∀ y ∈ A, |eval y u| ≤ K) ∧
    (∀ y ∈ S, (|eval y v| ≤ K → eval y u = eval y v) ∧
       (K ≤ eval y v → K ≤ eval y u) ∧ (eval y v ≤ -K → eval y u ≤ -K))

def Anti : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (L : ℕ), 1000 ≤ L →
    err L ≤ prob (fun x => |lin a x| ≤ 1) →
    ∑ i, min ((a i)^2) 1 ≤ (2:ℝ)^(20*L)

def Reduction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (L : ℕ), 1000 ≤ L →
    err L ≤ prob (fun x => |lin a x| ≤ 1) →
    ∑ i, min ((a i)^2) 1 ≤ (2:ℝ)^(20*L) →
    ∃ (d : ℕ) (B : Matrix ι (Fin d) ℤ) (v : Row d) (r : ι → ℝ),
      d ≤ L ∧ basisRows B ∧ small B L ∧ energy r ≤ (2:ℝ)^(20*L) ∧
        ∀ x, lin a x = lin r x + eval (view B x) v

def Frame : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ),
    1000 ≤ L → d ≤ L → small B L →
    ∃ V : Matrix (Fin d) (Fin d) ℝ, V.det ≠ 0 ∧
      (∀ j, energy (liftW B (V j)) ≤ (L:ℝ)^10) ∧
      (∀ y, prob (fun x => view B x = y) ≤ (L:ℝ)^(10*L) * |V.det|)

def Tail : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (L : ℕ) (R : ℝ),
    1000 ≤ L → 0 < R → energy a ≤ R^2 →
      prob (fun x => R * (L:ℝ)^4 < |lin a x|) ≤ 1 / (L:ℝ)^(2000*L)

def Cramer : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L d : ℕ) (B : Matrix ι (Fin d) ℤ)
    (H : Matrix (Fin d) (Fin d) ℤ) (V : Matrix (Fin d) (Fin d) ℝ) (u : Row d),
    1000 ≤ L → d ≤ L →
    (∀ j, energy (liftW B (V j)) ≤ (L:ℝ)^10) →
    (∀ i j, |eval (H i) (V j)| ≤ (L:ℝ)^9) →
    (∀ i, |eval (H i) u| ≤ (2:ℝ)^(20*L)) →
    1 ≤ (L:ℝ)^(15*L) * (|detR H| * |V.det|) →
    energy (liftW B u) ≤ (L:ℝ)^(150*L)

end
end Chow

