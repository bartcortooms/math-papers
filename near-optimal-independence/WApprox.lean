import WMon
import WMask

/-!
Transfer the deterministic-shift error through each signed grid kernel.
Only the second moment is used for the approximation error.
-/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W L k : ℕ}

private theorem swap_avg {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (f : I → J → ℝ) :
    (∑ i, p i * ∑ j, q j * f i j) = ∑ j, q j * ∑ i, p i * f i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_le {I : Type} [Fintype I] {c : ℝ} (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (one : (∑ i, p i) = 1) (f : I → ℝ)
    (hf : ∀ i, f i ≤ c) : (∑ i, p i * f i) ≤ c := by
  apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i))).trans
  rw [← sum_mul,one,one_mul]

private theorem part_approx (G : Grid W) (hk : k ≤ W) {P f g : Fn ι}
    (hP : ∀ x, 0 ≤ P x) (ha : Approx P f g L) (R : Finset ι) (z : Bits ι) :
    (∑ x, P x * (part G k (fun y => g y - f y) x R z)^2) ≤
      4 * Real.exp (-200 * (L:ℝ))^2 := by
  let e (x v : Bits ι) := g (shift x v) - f (shift x v)
  let K := ker G k R z
  let w := fun v => 2 * |K v|
  have size : (∑ v, |K v|) ≤ 2 := ker_le G hk R z
  have total : (∑ v, w v) ≤ 4 := by
    unfold w
    rw [← mul_sum]
    linarith only [size]
  have point (x : Bits ι) :
      (part G k (fun y => g y - f y) x R z)^2 ≤ ∑ v, w v * e x v ^ 2 := by
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun v => K v * e x v) (f := fun v => |K v|)
      (g := fun v => |K v| * e x v ^ 2)
      (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun v _ => by rw [mul_pow,← mul_assoc,← sq,sq_abs])
    apply cs.trans
    apply (mul_le_mul_of_nonneg_right size
      (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans
    exact le_of_eq (by simp only [w,mul_assoc,mul_sum])
  apply (sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (point x) (hP x))).trans
  rw [swap_avg P w (fun x v => e x v ^ 2)]
  have pos (v : Bits ι) : 0 ≤ w v := mul_nonneg (by norm_num) (abs_nonneg _)
  apply (sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (ha v) (pos v))).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right total (sq_nonneg _)

theorem B_approx (G : Grid W) (hk : k ≤ W) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    {P f g : Fn ι} (hP : ∀ x, 0 ≤ P x) (ha : Approx P f g L) :
    (∑ x, P x * B G k δ (fun y => g y - f y) x) ≤ 4 * Real.exp (-200 * (L:ℝ))^2 := by
  let D := fun x R z => (part G k (fun y => g y - f y) x R z)^2
  unfold B
  rw [swap_avg P (mask δ) (fun x R => ∑ z, fair ι * D x R z)]
  apply avg_le _ (mask_nn hd hu) (mask_total ι δ)
  intro R
  rw [swap_avg P (fun _ : Bits ι => fair ι) (fun x z => D x R z)]
  exact avg_le _ (fun _ => fair_nn ι) (fair_total ι) _ (part_approx G hk hP ha R)

private theorem avg_split {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (a b c : I → ℝ) (h : ∀ i, a i ≤ 2*b i + 2*c i) :
    (∑ i, p i * a i) ≤ 2 * (∑ i, p i * b i) + 2 * (∑ i, p i * c i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (h i) (hp i)).trans_eq (by ring)

theorem B_split (G : Grid W) (k : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (f g : Fn ι) (x : Bits ι) :
    B G k δ g x ≤ 2 * B G k δ f x + 2 * B G k δ (fun y => g y - f y) x := by
  unfold B
  apply avg_split _ (mask_nn hd hu)
  intro R
  apply avg_split _ (fun _ => fair_nn ι)
  intro z
  have eq : part G k (fun y => g y - f y) x R z =
      part G k g x R z - part G k f x R z := by
    simp only [part,mul_sub,sum_sub_distrib]
  rw [eq]
  linarith only [sq_nonneg (part G k g x R z - 2*part G k f x R z)]

#print axioms B_approx
#print axioms B_split

end
end Witness
