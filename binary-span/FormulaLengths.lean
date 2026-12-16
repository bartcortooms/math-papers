import FormulaHard
import Mathlib.Data.Nat.Log
/-!
Both versions of the all-length formula and depth estimate. The second
has the specific matrix and target of the construction given the code.
-/
namespace SharpSpan.Dyadic
open Finset Separation
noncomputable section
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

/-- At each layer all old signals are still available. Two inputs can be
chosen independently from the whole preceding layer, with arbitrary sharing. -/
def layer (α : Type) [DecidableEq α] : ℕ → Set (Signal α)
  | 0 => inputs α
  | d+1 => layer α d ∪ {h | ∃ f ∈ layer α d, ∃ g ∈ layer α d, ∃ φ : ℝ → ℝ → ℝ,
      (∀ a b c z, a ≤ c → b ≤ z → φ a b ≤ φ c z) ∧ h = fun x => φ (f x) (g x)}

omit [Fintype α] in
theorem unfold_layer {d : ℕ} {f : Signal α} (model : f ∈ layer α d) :
    ∃ n k, k ≤ d ∧ Form n k f := by
  induction d generalizing f with
  | zero => exact ⟨1,0,le_rfl,.source model⟩
  | succ d ih =>
    rw [layer] at model
    rcases model with old | ⟨g,hg,h,hh,φ,mon,rfl⟩
    · obtain ⟨n,k,hk,H⟩ := ih old
      exact ⟨n,k,by omega,H⟩
    · obtain ⟨n,k,hk,G⟩ := ih hg
      obtain ⟨m,l,hl,H⟩ := ih hh
      exact ⟨_,_,Nat.succ_le_succ (max_le hk hl),.join G H φ mon⟩

/-- On one pair of laws the same threshold test bound holds both for
small formulas and for shallow circuits of arbitrary size. -/
theorem Difficult.both {t : ℕ} {f : Signal α} (hard : Difficult t f) :
    ∃ p q, OnLevel p f 1 ∧ OnLevel q f 0 ∧
      ∀ (g : Signal α) (z : ℝ),
        (g ∈ layer α (t/8)) ∨ (∃ s d, s ≤ 2^(t/16) ∧ Form s d g) →
        prob p (fun x => z ≤ g x) - prob q (fun x => z ≤ g x) ≤ (1/2:ℝ)^(t/4) := by
  obtain ⟨p,q,hp,hq,gap⟩ := hard
  refine ⟨p,q,hp,hq,?_⟩
  rintro g z (depth|⟨s,d,size,model⟩)
  · obtain ⟨n,k,hk,form⟩ := unfold_layer depth
    exact gap n k g z form (Or.inl hk)
  · exact gap s d g z model (Or.inr size)

def rounds (N : ℕ) := 2^(Nat.log 2 N - 21)

theorem rounds_bounds {N : ℕ} (hN : 2^25 ≤ N) :
    16 ≤ rounds N ∧ 512*(4096*rounds N) ≤ N ∧ N < 1024*(4096*rounds N) := by
  have pos : N ≠ 0 := by omega
  have log : 25 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) pos).mpr hN
  have he : 512*(4096*rounds N) = 2^(Nat.log 2 N) := by
    unfold rounds
    rw [← mul_assoc,show (512:ℕ)*4096 = 2^21 by decide,← pow_add,
      show 21+(Nat.log 2 N-21) = Nat.log 2 N by omega]
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ,← he] at upper
  exact ⟨pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (by omega : 4 ≤ Nat.log 2 N - 21),he.le.trans (Nat.pow_log_le_self _ pos),by omega⟩

theorem formula_all_lengths (N : ℕ) (hN : 2^25 ≤ N) :
    ∃ d ≤ N, ∃ (cols : Fin N → Fin d → ZMod 2) (u : Fin d → ZMod 2), u ≠ 0 ∧
      Difficult (rounds N) (spanSignal cols u) := by
  obtain ⟨ht,hm,_⟩ := rounds_bounds hN
  let t := rounds N
  obtain ⟨A,ker⟩ := map_family (α := Fin (4096*t)) (W := Fin (128*t) → ZMod 2)
  have size : Fintype.card (Fin (128*t) → ZMod 2) = 2^(128*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  obtain ⟨ω,u,hu,hard⟩ := formula_in_family ht (Fintype.card_fin _) size A ker
  have small : 4096*t ≤ N := by unfold t; omega
  exact ⟨128*t,by omega,_,u,hu,difficult_padded (Fin.castLEEmb small) _ _ hard⟩

abbrev Selectors (t h : ℕ) := PinIdx (Fin (4096*t)) (Fin h) (Fin (128*t))

def formulaCols {t h : ℕ}
    (C : (Fin (4096*t) → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2)) :=
  pinCols C (seedRows C (Fin.castLEEmb (show 128*t ≤ 4096*t by omega)))

theorem formula_from_code {N h : ℕ} (hN : 2^25 ≤ N)
    (C : (Fin (4096*rounds N) → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (inter : Intersecting C) (size : h ≤ 128*(4096*rounds N)) :
    h + 2*(128*rounds N) ≤ N ∧ Fintype.card (Selectors (rounds N) h) ≤ N ∧
    pinTarget (Fin h) (Fin (128*rounds N)) ≠ 0 ∧
    ∀ e : Selectors (rounds N) h ↪ Fin N, Difficult (rounds N)
      (spanSignal (padCols e (formulaCols C)) (pinTarget (Fin h) (Fin (128*rounds N)))) := by
  obtain ⟨ht,hm,_⟩ := rounds_bounds hN
  refine ⟨by omega,?_,?_,?_⟩
  · simp only [Selectors,PinIdx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    omega
  · intro eq
    have one := congrArg (fun z : PinRows (Fin h) (Fin (128*rounds N)) =>
      z.2.2 ⟨0,by omega⟩) eq
    exact one_ne_zero (show (1:ZMod 2) = 0 from one)
  intro e
  let t := rounds N
  let idx := Fin.castLEEmb (show 128*t ≤ 4096*t by omega)
  let B := seedRows C idx
  have hw : Fintype.card (Fin (128*t) → ZMod 2) = 2^(128*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  obtain ⟨s,u,_,hard⟩ := formula_in_family ht (Fintype.card_fin _) hw (seedMap C B)
    (seed_kernel C B (seed_coverage C idx inter))
  have eq : spanSignal (pinCols C B) (pinTarget (Fin h) (Fin (128*t))) ∘ pinInput s u =
      spanSignal (fun i => seedMap C B s (shortInc {i})) u := by
    funext S
    simp only [Function.comp_apply,spanSignal,pin_span_iff C B s u S (seedMap C B s)
      (fun _ => rfl)]
  rw [← eq] at hard
  exact difficult_padded e _ _ (Difficult.lift _ (pin_base s u) hard)

#print axioms Difficult.both
#print axioms rounds_bounds
#print axioms formula_all_lengths
#print axioms formula_from_code

end
end SharpSpan.Dyadic
