import Balance
import FormulaGap
import Circuit
/-!
Semantic binary monotone real formulas. Unfolding a shared circuit
preserves the depth bound. The size parameter counts occurrences in
the unfolded expression, including constants.
-/
namespace SharpSpan.Dyadic
open Separation
noncomputable section
open scoped Classical

variable {α β I J : Type} [DecidableEq α] [DecidableEq β]
variable {s n d : ℕ} {f : Signal α}

inductive Form : ℕ → ℕ → Signal α → Prop
  | source {f} (h : f ∈ inputs α) : Form 1 0 f
  | join {n m d e f g} (l : Form n d f) (r : Form m e g)
      (φ : ℝ → ℝ → ℝ) (mono : ∀ a b c z, a ≤ c → b ≤ z → φ a b ≤ φ c z) :
      Form (n+m) (max d e+1) (fun x => φ (f x) (g x))

theorem Form.restrict {g : Signal β} (model : Form s d g)
    (ρ : Finset α → Finset β) (legal : ∀ h ∈ inputs β, h ∘ ρ ∈ inputs α) :
    Form s d (g ∘ ρ) := by
  induction model with
  | source h => exact .source (legal _ h)
  | join _ _ φ mono l r => exact .join l r φ mono

variable [Fintype α] {X : α → I → Bool} {Y : α → J → Bool} {P : I → J → Prop}

def values (X : α → I → Bool) (Y : α → J → Bool) (f : Signal α) : Score I J :=
  (fun i => f (marked X i),fun j => f (marked Y j))

theorem Form.active [Nonempty α] (model : Form s d f) :
    Active X Y P s (values X Y f) := by
  induction model with
  | source h =>
    rcases h with ⟨c,rfl⟩ | ⟨a,rfl⟩
    · exact .leaf (Classical.arbitrary α) fun _ _ _ bad => (lt_irrefl c bad).elim
    · apply Active.leaf a
      intro i j _ bad
      simp only [values,fails,mem_marked] at bad
      cases h : X a i <;> cases g : Y a j <;> simp [h,g,down] at bad ⊢
      norm_num at bad
  | join _ _ φ mono l r =>
    apply Active.step l r
    intro i j bad
    exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun le =>
      not_lt_of_ge (mono _ _ _ _ (le_of_not_gt h) le) bad

theorem Form.direct [Nonempty α] (model : Form s d f) (depth : d ≤ n)
    (bad : ∀ i j, P i j → fails (values X Y f) i j) :
    Protocol X Y n P := by
  induction model generalizing P n with
  | source h =>
    obtain ⟨a,ok⟩ := (Form.source h).active (X := X) (Y := Y) (P := P) |>.single le_rfl
    exact .leaf a fun i j hp => ok i j hp (bad i j hp)
  | @join n₁ n₂ d₁ d₂ f g l r φ mono ihl ihr =>
    cases n with
    | zero => omega
    | succ k =>
      apply Protocol.split (values X Y f).1 (values X Y f).2
      · exact ihl (by omega) fun _ _ z => z.2
      · apply ihr (by omega)
        intro i j h
        exact lt_of_not_ge fun le =>
          not_lt_of_ge (mono _ _ _ _ h.2 le) (bad i j h.1)

variable [Fintype I] [Fintype J] [Nonempty α] {p : I → ℝ} {q : J → ℝ} {t : ℕ}

theorem Form.transfer (model : Form s d f) (hm : Fintype.card α = 4096*t)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (lp : LocalProduct p X (1/16) (2*t)) (lq : LocalProduct q Y (1/2) (2*t))
    (z : ℝ) (budget : d ≤ n ∨ s*2^n ≤ 3^n) :
    prob p (fun i => z ≤ f (marked X i)) - prob q (fun j => z ≤ f (marked Y j)) ≤
      2 * 16^n * (1/2:ℝ)^t := by
  let R (i : I) (j : J) :=
    0 < p i ∧ 0 < q j ∧ z ≤ f (marked X i) ∧ ¬ z ≤ f (marked Y j)
  have bad : ∀ i j, R i j → fails (values X Y f) i j := fun _ _ h =>
    lt_of_lt_of_le (lt_of_not_ge h.2.2.2) h.2.2.1
  apply formula_gap hm hp hq lp lq
  rcases budget with short|small
  · exact model.direct short bad
  · exact model.active.balanced bad small

#print axioms Form.transfer

end
end SharpSpan.Dyadic
