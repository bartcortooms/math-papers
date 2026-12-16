import TransferLaw
import Mathlib.Tactic.Linarith

/-! Polynomial substitution in a single orientation. Both laws match,
so the same two norm bounds apply in both orientations. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι I : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem bit_sq {h : Fn ι} (hb : ∀ x, h x = 0 ∨ h x = 1)
    (x : Bits ι) : (h x)^2 ≤ 1 := by
  rcases hb x with hz | ho
  · norm_num [hz]
  · norm_num [ho]

theorem bit_norm {R h : Fn ι} (hr : ∀ x, 0 ≤ R x) (h1 : ∑ x, R x = 1)
    (hb : ∀ x, h x = 0 ∨ h x = 1) : (∑ x, R x * (h x)^2) ≤ 1 := by
  apply le_trans _ h1.le
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (hr x) (bit_sq hb x)

private theorem inner_le {R u v : Fn ι} {e : ℝ} (he : 0 ≤ e)
    (hr : ∀ x, 0 ≤ R x)
    (hu : (∑ x, R x * (u x)^2) ≤ 1)
    (hv : (∑ x, R x * (v x)^2) ≤ e^2) :
    |∑ x, R x * u x * v x| ≤ e := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r := fun x => R x * u x * v x) (f := fun x => R x * (u x)^2)
    (g := fun x => R x * (v x)^2)
    (fun x _ => mul_nonneg (hr x) (sq_nonneg _))
    (fun x _ => mul_nonneg (hr x) (sq_nonneg _))
    (fun _ _ => by ring)
  apply le_of_sq_le_sq _ he
  rw [sq_abs]
  exact cs.trans ((mul_le_of_le_one_left
    (sum_nonneg fun x _ => mul_nonneg (hr x) (sq_nonneg _)) hu).trans hv)

theorem approx_base {R f p : Fn ι} {L : ℕ} (h : Approx R f p L) :
    (∑ x, R x * (p x - f x)^2) ≤ Real.exp (-200 * (L:ℝ))^2 := by
  have pos (x : Bits ι) : shift x (fun _ => true) = x := by
    funext j
    simp [shift]
  simpa only [pos] using h (fun _ => true)

private theorem one_error {R T g f p a : Fn ι} {W k L : ℕ} {φ : ℤ → ℝ}
    (hs : Smooth W k φ) (hr : ∀ x, 0 ≤ R x) (hr1 : ∑ x, R x = 1)
    (ht : ∀ x, 0 ≤ T x) (ht1 : ∑ x, T x = 1)
    (hmr : Match R (2*(2*k+W))) (hmt : Match T (2*(2*k+W)))
    (ha : ∀ x, a x = 0 ∨ a x = 1)
    (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hit : ∀ x, a x * f x = a x)
    (miss : ∀ x, f x * g x = 0)
    (ar : Approx R f p L) (at' : Approx T f p L) :
    |(∑ x, R x * a x * K φ T g x) +
      (∑ x, R x * a x * (K φ T (fun y => p y * g y) x - p x * K φ T g x))| ≤
      2 * Real.exp (-200 * (L:ℝ)) := by
  let e := Real.exp (-200 * (L:ℝ))
  have ep : 0 ≤ e := (Real.exp_pos _).le
  have masked : (∑ x, T x * (p x * g x)^2) ≤ e^2 := by
    apply le_trans _ (approx_base at')
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (ht x)
    have h : p x * g x = (p x - f x) * g x := by rw [sub_mul, miss, sub_zero]
    rw [h, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (bit_sq hg x)
  have cut : (∑ x, R x * (a x * K φ T g x)^2) ≤ 1 := by
    apply le_trans _ ((kernel_norm hs hmr ht hmt g).trans (bit_norm ht ht1 hg))
    apply sum_le_sum
    intro x _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (bit_sq ha x)) (hr x)
  have left := inner_le ep hr (bit_norm hr hr1 ha)
    ((kernel_norm hs hmr ht hmt (fun x => p x * g x)).trans masked)
  have right := inner_le (u := fun x => a x * K φ T g x) ep hr cut (approx_base ar)
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans ((add_le_add left right).trans_eq (two_mul e).symm))
  congr 1
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have aux := congrArg (fun z => R x * z * K φ T g x) (hit x)
  dsimp at aux
  linarith only [aux]

theorem gap_comm [Fintype I] {R T F g : Fn ι} {f p a : I → Fn ι}
    {W k L : ℕ} {φ : ℤ → ℝ}
    (hs : Smooth W k φ) (hr : ∀ x, 0 ≤ R x) (hr1 : ∑ x, R x = 1)
    (ht : ∀ x, 0 ≤ T x) (ht1 : ∑ x, T x = 1)
    (hmr : Match R (2*(2*k+W))) (hmt : Match T (2*(2*k+W)))
    (ha : ∀ i x, a i x = 0 ∨ a i x = 1)
    (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hsum : ∀ x, ∑ i, a i x = F x)
    (hit : ∀ i x, a i x * f i x = a i x)
    (miss : ∀ i x, f i x * g x = 0)
    (ar : ∀ i, Approx R (f i) (p i) L) (at' : ∀ i, Approx T (f i) (p i) L) :
    |gap φ R T F g + comm φ R T g a p| ≤
      (Fintype.card I : ℝ) * (2 * Real.exp (-200 * (L:ℝ))) := by
  have split : gap φ R T F g = ∑ i, ∑ x, R x * a i x * K φ T g x := by
    rw [gap, sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun x _ => by rw [← hsum, mul_sum, sum_mul]
  rw [split, comm, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_card_nsmul _ _ _ (fun i _ =>
    one_error hs hr hr1 ht ht1 hmr hmt (ha i) hg (hit i) (miss i) (ar i) (at' i)) |>.trans
  simp

#print axioms gap_comm
end
end CircuitTransfer
