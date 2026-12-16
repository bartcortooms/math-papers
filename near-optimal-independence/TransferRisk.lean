import TransferThin
import TransferForm
import TransferCert
import Mathlib.Tactic.Positivity

/-! A switching estimate for formulas measured by terminal occurrences.
At each level the costs of failures below the conjunction add, while one
switching step suffices for all of its children together. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness

def survival (d D : ℕ) : ℝ := (1/128:ℝ) * (1/(128*(D:ℝ)))^(d-1)

private theorem prob_le_one (D : ℕ) (hD : 1 ≤ D) : 1/(128*(D:ℝ)) ≤ 1 := by
  have one : (1:ℝ) ≤ D := by exact_mod_cast hD
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem survival_pos (d D : ℕ) (hD : 1 ≤ D) : 0 < survival d D := by
  unfold survival
  positivity

theorem survival_le_one (d D : ℕ) (hD : 1 ≤ D) : survival d D ≤ 1 := by
  unfold survival
  exact mul_le_one₀ (by norm_num) (by positivity)
    (pow_le_one₀ (by positivity) (prob_le_one D hD))

variable {ι : Type} [DecidableEq ι] {d e m n w D : ℕ} {f g : Fn ι}

private theorem literal_easy (i : ι) (v : Bool) (x : Bits ι) (S : Finset ι) :
    Easy (literal i v) x S 1 := by
  by_cases live : i ∈ S
  · apply Easy.query i live
    intro b
    apply Easy.leaf
    intro y hy
    simp only [literal, hy i (notMem_erase i S)]
  · apply Easy.leaf
    intro y hy
    simp only [literal, hy i live]

omit [DecidableEq ι] in
private theorem no_terminals (hf : Form d n f) (hn : n = 0) (x y : Bits ι) :
    f x = f y := by
  induction hf with
  | one => rfl
  | lit => omega
  | cons _ _ _ ig ih =>
    simp only [dual, ig (by omega), ih (by omega)]

open scoped Classical in
private def fail (f : Fn ι) (w : ℕ) (x : Bits ι) (S : Finset ι) : ℝ :=
  if Certificates (specialize f x S) w 0 then 0 else 1

/-- A zero product has a zero factor. If the first child is easy, its
path at the given input certifies either polarity. -/
private theorem fail_cons (f g : Fn ι) (b : Bool) (w : ℕ) (x : Bits ι) (S : Finset ι) :
    fail (fun y => dual b f y * g y) w x S ≤ bad f w x S + fail g w x S := by
  classical
  by_cases he : Easy f x S w
  · by_cases hg : Certificates (specialize g x S) w 0
    · have good : Certificates (specialize (fun y => dual b f y * g y) x S) w 0 := by
        intro y hy
        change dual b f (splice x S y) * specialize g x S y = 0 at hy
        rcases mul_eq_zero.mp hy with first | rest
        · obtain ⟨A, size, force⟩ := easy_cert he (specialize f x S y) y rfl
          refine ⟨A, size, ?_⟩
          intro z hz
          have eq : f (splice x S z) = f (splice x S y) := force z hz
          change dual b f (splice x S z) * g (splice x S z) = 0
          unfold dual at first ⊢
          rw [eq, first, zero_mul]
        · obtain ⟨A, size, force⟩ := hg y rest
          refine ⟨A, size, ?_⟩
          intro z hz
          change dual b f (splice x S z) * specialize g x S z = 0
          rw [force z hz, mul_zero]
      simp [fail, bad, good, he, hg]
    · simp only [fail, bad, if_pos he, if_neg hg]
      split <;> norm_num
  · simp only [fail, bad, if_neg he]
    split <;> split <;> norm_num

variable [Fintype ι]

private def avg (p : ℝ) (A : Bits ι → Finset ι → ℝ) :=
  ∑ x, fair ι * ∑ S, mask p S * A x S

private theorem avg_mono {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {A B : Bits ι → Finset ι → ℝ} (h : ∀ x S, A x S ≤ B x S) : avg p A ≤ avg p B :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h x S) (mask_nn hp hu S)) (fair_nn ι)

private theorem avg_add (p : ℝ) (A B : Bits ι → Finset ι → ℝ) :
    avg p (fun x S => A x S + B x S) = avg p A + avg p B := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_const (ι : Type) [DecidableEq ι] [Fintype ι] (p c : ℝ) :
    avg p (fun (_ : Bits ι) _ => c) = c := by
  simp only [avg, ← sum_mul, mask_total, fair_total, one_mul]

private theorem risk_le_one (f : Fn ι) (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    risk f D p ≤ 1 := by
  refine le_trans (avg_mono hp hu (A := bad f D) (B := fun _ _ => 1) ?_) (avg_const ι p 1).le
  intro x S
  unfold bad
  split <;> norm_num

/-- Charge a missing zero certificate to one failed child at the preceding depth. -/
private theorem fail_bound {p B : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hB : 0 ≤ B)
    (hw : 1 ≤ w) (hf : Form e n f) (he : e = d+1)
    (prev : ∀ {g : Fn ι} {m : ℕ}, Form d m g → risk g w p ≤ (d:ℝ)*m*B) :
    avg p (fail f w) ≤ (d:ℝ)*n*B := by
  classical
  induction hf with
  | one =>
    have ok (x : Bits ι) (S : Finset ι) :
        Certificates (specialize (fun _ => 1) x S) w 0 := by
      intro y hy
      simp [specialize] at hy
    simp [avg, fail, ok]
  | lit _ i v =>
    have ok (x : Bits ι) (S : Finset ι) :
        Certificates (specialize (literal i v) x S) w 0 := by
      intro y hy
      obtain ⟨A, size, force⟩ := easy_cert (literal_easy i v x S) 0 y hy
      exact ⟨A, size.trans hw, force⟩
    simp only [avg, fail, ok, if_true, mul_zero, sum_const_zero]
    positivity
  | @cons e m n g h b child _ _ ih =>
    have eq : e = d := by omega
    subst e
    calc
      _ ≤ avg p (fun x S => bad g w x S + fail h w x S) :=
        avg_mono hp hu (fail_cons g h b w)
      _ = risk g w p + avg p (fail h w) := avg_add p _ _
      _ ≤ (d:ℝ)*m*B + d*n*B := add_le_add (prev child) (ih rfl)
      _ = _ := by push_cast; ring

private theorem stage {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hw : 1 ≤ w)
    (hf : Form (d+1) n f) (hn : 1 ≤ n)
    (prev : ∀ {g : Fn ι} {m : ℕ}, Form d m g →
      risk g w p ≤ (d:ℝ)*m*(2*(1/2:ℝ)^D)) :
    risk f D (p * (1/(128*(w:ℝ)))) ≤ ((d+1:ℕ):ℝ)*n*(2*(1/2:ℝ)^D) := by
  classical
  let B := 2*(1/2:ℝ)^D
  have hB : 0 ≤ B := by unfold B; positivity
  let q := 1/(128*(w:ℝ))
  have bound (x : Bits ι) (S : Finset ι) :
      risk (specialize f x S) D q ≤ fail f w x S + B := by
    by_cases hc : Certificates (specialize f x S) w 0
    · rw [fail, if_pos hc, zero_add]
      exact cert_switch (fun y => hf.bit (splice x S y)) hw hc (Or.inl rfl) D
    · rw [fail, if_neg hc]
      exact (risk_le_one _ _ (by positivity) (prob_le_one w hw)).trans
        (le_add_of_nonneg_right hB)
  rw [risk_comp]
  calc
    _ ≤ avg p (fun x S => fail f w x S + B) := avg_mono hp hu bound
    _ = avg p (fail f w) + B := by rw [avg_add p (fail f w) (fun _ _ => B), avg_const]
    _ ≤ (d:ℝ)*n*B + B := add_le_add_left (fail_bound hp hu hB hw hf rfl prev) B
    _ ≤ (d:ℝ)*n*B + n*B :=
      add_le_add le_rfl (le_mul_of_one_le_left hB (by exact_mod_cast hn))
    _ = _ := by unfold B; push_cast; ring

private theorem depth_zero {g : Fn ι} {m : ℕ} (hg : Form 0 m g) : risk g 1 1 = 0 := by
  have easy (x : Bits ι) (S : Finset ι) : Easy g x S 1 := by
    cases hg with
    | one => exact Easy.leaf fun _ _ => rfl
    | lit _ i v => exact literal_easy i v x S
  simp [risk, bad, easy]

/-- At the bottom level a literal needs only one query. Every subsequent
level uses width D. A formula with no terminals is constant at every depth. -/
theorem form_risk (hf : Form d n f) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    risk f D (survival d D) ≤ (d:ℝ) * n * (2*(1/2:ℝ)^D) := by
  induction d generalizing n f with
  | zero => omega
  | succ d ih =>
    by_cases empty : n = 0
    · have easy (x : Bits ι) (S : Finset ι) : Easy f x S D :=
        Easy.leaf fun y _ => no_terminals hf empty y x
      simp [risk, bad, easy, empty]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero empty
    cases d with
    | zero =>
      have h := stage (D := D) zero_le_one le_rfl (w := 1) le_rfl hf hn
        (fun hg => by rw [depth_zero hg]; simp)
      simpa only [survival, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul] using h
    | succ d =>
      have eq : survival (d+1+1) D = survival (d+1) D * (1/(128*(D:ℝ))) := by
        simp only [survival, Nat.add_sub_cancel, pow_succ, mul_assoc]
      rw [eq]
      exact stage (survival_pos _ _ hD).le (survival_le_one _ _ hD) hD hf hn
        (fun hg => ih hg (by omega))

#print axioms form_risk

end
end CircuitTransfer
