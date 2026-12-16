import DPoly

/-! From a bounded degree-d test to the Euclidean norm of the degree-d
Chow vector. We use the positive sign convention on zero scores. -/
namespace Chow.Deg
noncomputable section
open Finset
namespace FinalProof

variable {ι : Type} {d : ℕ} {p : Cube ι → ℝ}

theorem poly_of_atMost (h : Hierarchy.AtMost d p) : Poly d p := by
  induction h with
  | zero => exact Poly.zero
  | term S hS =>
    rw [← chi_hierarchy]
    exact Poly.term S hS
  | add _ _ hp hq => exact hp.add hq
  | scale a _ hp => exact hp.scale a

private theorem signed_half (u v : ℝ) (hv : |v| ≤ 1) :
    |sgn u - v| / 2 ≤ 1 ∧ sgn u - v = 2 * (sgn u * (|sgn u - v| / 2)) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hv
  unfold sgn
  split
  · rw [abs_of_nonpos (by linarith : -1-v ≤ 0)]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-v)]
    constructor <;> linarith

variable [Fintype ι] [DecidableEq ι]

theorem dual {T : Cube ι → ℝ} (hT : Poly d T) (D : Cube ι → ℝ) :
    (avg (fun x => D x * T x))^2 ≤ ms T * moments d D := by
  let a (S : Finset ι) := if S.card ≤ d then mom D S else 0
  have ha : (∑ S, (a S)^2) = moments d D := by
    refine sum_congr rfl fun S _ => ?_
    unfold a
    split <;> simp
  have ht : (∑ S, (mom T S)^2) = ms T := by
    rw [← ms_expansion, ← hT.expand]
  have hh : avg (fun x => D x * T x) = ∑ S, mom T S * a S := by
    calc
      _ = avg (fun x => D x * expansion (mom T) x) :=
        congrArg (fun f => avg (fun x => D x * f x)) hT.expand
      _ = _ := by
        rw [expansion_pair]
        refine sum_congr rfl fun S _ => ?_
        by_cases h : S.card ≤ d
        · simp [a, h]
        · simp [hT.out S (not_le.mp h)]
  rw [hh, ← ht, ← ha]
  exact sum_mul_sq_le_sq_mul_sq univ (mom T) a

private theorem error_round (N : ℕ) :
    (err N)^2 * (2 : ℝ)^(2*(N/2)) ≤ (err (N/2))^2 := by
  let b := N / 2
  have h : err N ≤ err (2*b) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold b; omega))
  calc
    _ ≤ (err (2*b))^2 * (2 : ℝ)^(2*b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold err; positivity) h 2)
        (by positivity)
    _ = (err b)^2 := by
      rw [err, err, Nat.mul_comm 2 b, pow_mul]
      field_simp

theorem test_bound (D w : Cube ι → ℝ) (N : ℕ)
    (hs : ∀ x, D x = 2 * (sgn (p x) * w x)) (h : Test d p w (N/2)) :
    (err N)^2 ≤ moments d D := by
  obtain ⟨T, hT, hms, ht⟩ := h
  have hc : err (N/2) ≤ avg (fun x => D x * T x) := by
    have he : avg (fun x => D x * T x) =
        2 * avg (fun x => (sgn (p x) * w x) * T x) := by
      simp only [avg, hs, mul_assoc, ← mul_sum, mul_div_assoc]
    rw [he]
    linarith only [ht, show 0 ≤ err (N/2) by unfold err; positivity]
  have hn : 0 ≤ moments d D := sum_nonneg fun _ _ => by split <;> positivity
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2*(N/2)) by positivity)
  calc
    _ ≤ (err (N/2))^2 := error_round N
    _ ≤ (avg (fun x => D x * T x))^2 :=
      pow_le_pow_left₀ (by unfold err; positivity) hc 2
    _ ≤ ms T * moments d D := dual hT D
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hms hn

theorem mass_half (L : ℕ) (D : Cube ι → ℝ) (h : err L ≤ avg (fun x => |D x|)) :
    budget (L+3) ≤ avg (fun x => |D x| / 2) := by
  have hs : err (L+3) = err L / 8 := by
    rw [err, err, pow_add]
    ring
  have ha : avg (fun x => |D x| / 2) = avg (fun x => |D x|) / 2 := by
    rw [avg, avg, ← sum_div, div_right_comm]
  rw [budget, hs, ha]
  nlinarith only [h, sq_nonneg (err L), show 0 ≤ err L by unfold err; positivity]

theorem finish (L N : ℕ) (ha : AtMass d (L+3) (N/2)) (g : Cube ι → ℝ)
    (hp : Hierarchy.AtMost d p) (hg : ∀ x, |g x| ≤ 1)
    (hm : err L ≤ avg (fun x => |Hierarchy.label p x - g x|)) :
    (err N)^2 ≤ Hierarchy.chowSq d (fun x => Hierarchy.label p x - g x) := by
  let D (x : Cube ι) := Hierarchy.label p x - g x
  let w (x : Cube ι) := |D x| / 2
  have hw : wt w := fun x => ⟨div_nonneg (abs_nonneg _) (by norm_num),
    (signed_half (p x) (g x) (hg x)).1⟩
  have hs (x : Cube ι) : D x = 2 * (sgn (p x) * w x) :=
    (signed_half (p x) (g x) (hg x)).2
  have ht := ha ι p w (poly_of_atMost hp) hw (mass_half L D hm)
  have he : moments d D = Hierarchy.chowSq d D := by
    simp only [moments, mom, chi_hierarchy, Hierarchy.chowSq, Hierarchy.moment]
    rfl
  exact (test_bound D w N hs ht).trans_eq he

end FinalProof

theorem final_bound : Final := by
  intro h r hr
  obtain ⟨C, L₀, ha⟩ := h r hr
  refine ⟨C, L₀, ?_⟩
  intro L hL ι _ _ p g hp hg _ hm
  exact FinalProof.finish L _ (ha L hL) g hp hg hm

#print axioms Chow.Deg.final_bound

end
end Chow.Deg
