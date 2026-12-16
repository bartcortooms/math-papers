import HierarchyTarget
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! Disjoint signs, moments and a two-sign selector. -/
namespace Hierarchy.Switch
noncomputable section
open Finset

variable {ι κ : Type}

def join (f : Cube ι → ℝ) (g : Cube κ → ℝ) (x : Cube (ι ⊕ κ)) : ℝ :=
  f (x ∘ Sum.inl) * g (x ∘ Sum.inr)

abbrev Inputs (ι κ : Type) := (ι ⊕ κ) ⊕ Bool

def tri (F : Cube ι → Cube κ → Cube Bool → ℝ) (x : Cube (Inputs ι κ)) : ℝ :=
  F ((x ∘ Sum.inl) ∘ Sum.inl) ((x ∘ Sum.inl) ∘ Sum.inr) (x ∘ Sum.inr)

lemma chi_join (A : Finset ι) (B : Finset κ) :
    chi (A.disjSum B) = join (chi A) (chi B) := by
  ext x
  exact prod_disjSum A B (fun i => bit (x i))

lemma homogeneous_join {d e : ℕ} {p : Cube ι → ℝ} {q : Cube κ → ℝ}
    (hp : Homogeneous d p) (hq : Homogeneous e q) : Homogeneous (d+e) (join p q) := by
  induction hp with
  | zero => unfold join; simpa using (Homogeneous.zero (ι := ι ⊕ κ) (d := d+e))
  | term S hS =>
    induction hq with
    | zero => unfold join; simpa using (Homogeneous.zero (ι := ι ⊕ κ) (d := d+e))
    | term T hT =>
      rw [← chi_join]
      exact Homogeneous.term _ (by rw [card_disjSum, hS, hT])
    | add _ _ h₁ h₂ =>
      unfold join
      simpa only [join, mul_add] using h₁.add h₂
    | scale a _ h =>
      unfold join
      simpa only [join, mul_left_comm] using h.scale a
  | add _ _ h₁ h₂ =>
    unfold join
    simpa only [join, add_mul] using h₁.add h₂
  | scale a _ h =>
    unfold join
    simpa only [join, mul_assoc] using h.scale a

lemma one_homogeneous (ι : Type) : Homogeneous 0 (fun _ : Cube ι => 1) := by
  simpa [chi] using Homogeneous.term (∅ : Finset ι) (d := 0) rfl

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma avg_pair (F : Cube ι → Cube κ → ℝ) :
    avg (fun x : Cube (ι ⊕ κ) => F (x ∘ Sum.inl) (x ∘ Sum.inr)) =
    avg (fun x => avg (fun y => F x y)) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ Bool
  unfold avg
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_equiv e (fun x => F (x ∘ Sum.inl) (x ∘ Sum.inr)) (fun z => F z.1 z.2) (fun _ => rfl),
    Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm (Fintype.card (Cube κ) : ℝ)]

lemma avg_join (p : Cube ι → ℝ) (q : Cube κ → ℝ) :
    avg (join p q) = avg p * avg q := by
  rw [show join p q = fun x => (fun a b => p a * q b) (x ∘ Sum.inl) (x ∘ Sum.inr) from rfl,
    avg_pair (fun a b => p a * q b)]
  simp only [avg, ← mul_sum, mul_div_assoc, ← sum_mul, div_mul_eq_mul_div]

lemma moment_join (p : Cube ι → ℝ) (q : Cube κ → ℝ) (A : Finset ι) (B : Finset κ) :
    moment (join p q) (A.disjSum B) = moment p A * moment q B := by
  unfold moment
  rw [chi_join, ← avg_join]
  apply congrArg avg
  ext x
  simp only [join]
  ring

lemma avg_const (c : ℝ) : avg (fun _ : Cube ι => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card (Cube ι) := by positivity
  field_simp

lemma moment_nil (p : Cube ι → ℝ) : moment p ∅ = avg p := by simp [moment, chi]

lemma moment_add (p q : Cube ι → ℝ) (S : Finset ι) :
    moment (fun x => p x + q x) S = moment p S + moment q S := by
  simp only [moment, avg, add_mul, sum_add_distrib, add_div]

lemma moment_sub (p q : Cube ι → ℝ) (S : Finset ι) :
    moment (fun x => p x - q x) S = moment p S - moment q S := by
  simp only [moment, avg, sub_mul, sum_sub_distrib, sub_div]

lemma moment_div (p : Cube ι → ℝ) (c : ℝ) (S : Finset ι) :
    moment (fun x => p x / c) S = moment p S / c := by
  simp only [moment, avg, div_mul_eq_mul_div, ← sum_div, div_right_comm]

def t (s : Cube Bool) := (bit (s false) + bit (s true)) / 2
def on (s : Cube Bool) := |t s|
def off (s : Cube Bool) := 1 - on s

lemma t_homogeneous : Homogeneous 1 t := by
  have h := Homogeneous.scale (1/(2:ℝ))
    ((Homogeneous.term ({false} : Finset Bool) (d := 1) (by simp)).add
      (Homogeneous.term {true} (d := 1) (by simp)))
  convert h using 1
  ext s
  simp only [t, chi, prod_singleton]
  ring

lemma t_cases (s : Cube Bool) : t s = 0 ∨ t s = 1 ∨ t s = -1 := by
  unfold t
  cases s false <;> cases s true <;> norm_num [bit]

lemma avg_four (F : Cube Bool → ℝ) :
    avg F =
      (F (fun _ => false) + F (fun a => a) + F (fun a => !a) + F (fun _ => true)) / 4 := by
  let e : (Bool × Bool) ≃ Cube Bool :=
    { toFun := fun z a => if a then z.2 else z.1
      invFun := fun s => (s false, s true)
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext a; cases a <;> rfl }
  have h₀ : e (false, false) = fun _ => false := by ext a; cases a <;> rfl
  have h₁ : e (false, true) = fun a => a := by ext a; cases a <;> rfl
  have h₂ : e (true, false) = fun a => !a := by ext a; cases a <;> rfl
  have h₃ : e (true, true) = fun _ => true := by ext a; cases a <;> rfl
  unfold avg
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h₀, h₁, h₂, h₃]
  norm_num [Cube]
  ring

lemma avg_t : avg t = 0 := by rw [avg_four]; norm_num [t, bit]
lemma avg_on : avg on = 1/2 := by rw [avg_four]; norm_num [on, t, bit]
lemma avg_off : avg off = 1/2 := by rw [avg_four]; norm_num [off, on, t, bit]

end
end Hierarchy.Switch
