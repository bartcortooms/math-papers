import GainDefs

/-! Two estimates of the grid energy of the selected high spectrum.
One uses the tail bound for every fixed shift. The other moves the
selection inside the fair average and keeps a single selector for all
masks and auxiliary signs. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] {j l W k : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem true_shift (v : Bits ι) : shift (fun _ => true) v = v := by
  funext i
  unfold shift
  cases v i <;> rfl

private theorem grid_sum (G : Grid W) (k : ℕ) (δ : ℝ) (pick p : I → Fn ι) (j : ℕ) :
    (∑ S ∈ upperSets ι j, B G k δ (spec pick p S) (fun _ => true)) =
      ∑ R, mask δ R * ∑ z, fair ι *
        ∑ S ∈ upperSets ι j, (part G k (spec pick p S) (fun _ => true) R z)^2 := by
  simp only [B, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  rw [sum_comm]

/-- At fixed mask and signs the signed kernel has total absolute mass
at most two. Cauchy–Schwarz therefore costs at most four after squaring. -/
private theorem tail_grid {pick p : I → Fn ι} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ v, tailSq j (chosen pick p v) ≤ C)
    (G : Grid W) (hk : k ≤ W) (R : Finset ι) (z : Bits ι) :
    (∑ S ∈ upperSets ι j, (part G k (spec pick p S) (fun _ => true) R z)^2) ≤ 4*C := by
  let K := ker G k R z
  let e (S : Finset ι) (v : Bits ι) := hat (chosen pick p v) S
  have mass : (∑ v, |K v|) ≤ 2 := ker_le G hk R z
  have point (S : Finset ι) : (part G k (spec pick p S) (fun _ => true) R z)^2 ≤
      2 * ∑ v, |K v| * e S v ^ 2 := by
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun v => K v * e S v) (f := fun v => |K v|)
      (g := fun v => |K v| * e S v ^ 2)
      (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun v _ => by rw [mul_pow, ← mul_assoc, ← sq, sq_abs])
    simp only [part, true_shift]
    exact cs.trans (mul_le_mul_of_nonneg_right mass
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc
    _ ≤ ∑ S ∈ upperSets ι j, 2 * ∑ v, |K v| * e S v ^ 2 :=
      sum_le_sum fun S _ => point S
    _ = 2 * ∑ v, |K v| * tailSq j (chosen pick p v) := by
      rw [← mul_sum, sum_comm]
      simp only [tailSq, mul_sum, e]
    _ ≤ 2 * ∑ v, |K v| * C := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hs v) (abs_nonneg _)
    _ ≤ 4*C := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right mass hc]

theorem spec_small (hl : 1 ≤ l) {pick p : I → Fn ι}
    (hs : ∀ v, tailSq j (chosen pick p v) ≤ Real.exp (-170*(l:ℝ)))
    (G : Grid W) {k : ℕ} (hk : k ≤ W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (∑ S ∈ upperSets ι j, B G k δ (spec pick p S) (fun _ => true)) ≤
      Real.exp (-160*(l:ℝ)) := by
  let C := Real.exp (-170*(l:ℝ))
  have hc : 0 ≤ C := (Real.exp_pos _).le
  rw [grid_sum]
  calc
    _ ≤ ∑ R : Finset ι, mask δ R * ∑ _z : Bits ι, fair ι * (4*C) := by
      apply sum_le_sum
      intro R _
      apply mul_le_mul_of_nonneg_left _ (mask_nn hd hu R)
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (tail_grid hc hs G hk R z) (fair_nn ι)
    _ = 4*C := by simp only [← sum_mul, fair_total, mask_total, one_mul]
    _ ≤ _ := by
      rw [show -160*(l:ℝ) = 10*l + -170*l by ring, Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ hc
      have low : (1:ℝ) ≤ l := by exact_mod_cast hl
      linarith only [low, Real.add_one_le_exp (10*(l:ℝ))]

/-- Taking the signed kernel in the shift variable commutes with the
Walsh transform in the original input. The selector still acts on x. -/
private theorem spec_part (pick p : I → Fn ι) (G : Grid W) (k : ℕ)
    (S R : Finset ι) (z : Bits ι) :
    part G k (spec pick p S) (fun _ => true) R z =
      hat (fun x => ∑ i, pick i x * part G k (p i) x R z) S := by
  simp only [part, true_shift, spec, hat, chosen, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  ring

private theorem upper_energy (j : ℕ) (g : Fn ι) :
    (∑ S ∈ upperSets ι j, (hat g S)^2) ≤ ∑ x, fair ι * (g x)^2 := by
  have full := gram (match_Q ι (2*Fintype.card ι)) (hat g)
    (fun U h => (not_lt.mpr (card_le_univ U) h).elim)
  simp only [Q, inversion] at full
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq
    full.symm

variable [Nonempty I]

omit [Fintype ι] [DecidableEq ι] in
/-- Extend the partial selector at inputs with no chosen child. The
extension works simultaneously for every possible array of child values. -/
private theorem extend_pick {pick : I → Fn ι}
    (hb : ∀ i x, pick i x = 0 ∨ pick i x = 1)
    (hun : ∀ x i j, pick i x = 1 → pick j x = 1 → i = j) :
    ∃ sel : Bits ι → I, ∀ x (a : I → ℝ), (∑ i, pick i x * a i)^2 ≤ (a (sel x))^2 := by
  refine Classical.axiomOfChoice (β := fun _ : Bits ι => I)
    (r := fun x j => ∀ a : I → ℝ, (∑ i, pick i x * a i)^2 ≤ (a j)^2) ?_
  intro x
  by_cases hit : ∃ i, pick i x = 1
  · obtain ⟨i, hi⟩ := hit
    refine ⟨i, ?_⟩
    intro a
    rw [sum_eq_single_of_mem i (mem_univ i), hi, one_mul]
    intro t _ hti
    have zero := (hb t x).resolve_right (fun ht => hti (hun x t i ht hi))
    rw [zero, zero_mul]
  · have zero (i) := (hb i x).resolve_right (fun hi => hit ⟨i, hi⟩)
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨i, ?_⟩
    intro a
    simpa [zero] using sq_nonneg (a i)

private theorem selected_grid (G : Grid W) (k : ℕ) (δ : ℝ) (g : Bits ι → Fn ι) :
    (∑ x, fair ι * B G k δ (g x) x) =
      ∑ R, mask δ R * ∑ z, fair ι * ∑ x, fair ι * (part G k (g x) x R z)^2 := by
  simp only [B, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  ring

theorem spec_grid_bound {pick p : I → Fn ι}
    (hb : ∀ i x, pick i x = 0 ∨ pick i x = 1)
    (hun : ∀ x i j, pick i x = 1 → pick j x = 1 → i = j)
    (G : Grid W) {k : ℕ} (_hk : k ≤ W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) {M : ℝ}
    (hm : ∀ sel : Bits ι → I, (∑ x, fair ι * B G k δ (p (sel x)) x) ≤ M) :
    (∑ S ∈ upperSets ι j, B G k δ (spec pick p S) (fun _ => true)) ≤ M := by
  obtain ⟨sel, point⟩ := extend_pick hb hun
  apply le_trans _ (hm sel)
  rw [grid_sum, selected_grid G k δ (fun x => p (sel x))]
  apply sum_le_sum
  intro R _
  apply mul_le_mul_of_nonneg_left _ (mask_nn hd hu R)
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (fair_nn ι)
  simp_rw [spec_part]
  apply (upper_energy _ _).trans
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (point x (fun i => part G k (p i) x R z)) (fair_nn ι)

#print axioms spec_small
#print axioms spec_grid_bound

end
end CircuitTransfer
