import TransferGram
import ReviewBridge
import ReviewMatch

/-! Marginal matching, two-law symmetry and the cancellation of the
accept-accept term, including the empty support. -/
namespace CircuitTransfer
noncomputable section
open Finset Witness
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem match_Q (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    Match (Q ι) q := by
  apply Review.match_of_zero_bias (Q ι) q (fair_total ι)
  intro A hA _
  have law_eq (x : Bits ι) : law (fun _ => 0) x = Q ι x := by
    simp [Q, fair, law]
  simp_rw [← law_eq]
  rw [law_chi]
  obtain ⟨i,hi⟩ := hA
  exact prod_eq_zero hi rfl

theorem match_down {R : Fn ι} {q t : ℕ} (hm : Match R q) (ht : t ≤ q) :
    Match R t := fun S hs => hm S (hs.trans ht)

theorem moment {R : Fn ι} {q : ℕ} (hm : Match R q)
    (S : Finset ι) (hs : S.card ≤ q) :
    (∑ x, R x * chi S x) = if S = ∅ then 1 else 0 := by
  let res (x : Bits ι) : S → Bool := fun i => x i
  let val (v : S → Bool) := ∏ i : S, sign (v i)
  have fiber (v : S → Bool) :
      (∑ x, if res x = v then R x else 0) = (1/2:ℝ)^S.card := by
    let z : Bits ι := fun i => if h : i ∈ S then v ⟨i,h⟩ else false
    have same (x : Bits ι) : (∀ i ∈ S, x i = z i) ↔ res x = v := by
      constructor
      · intro eq
        funext i
        simpa only [res,z,dif_pos i.property] using eq i i.property
      · intro eq i hi
        simpa only [res,z,dif_pos hi] using congrFun eq ⟨i,hi⟩
    simpa only [same] using hm S hs z
  calc
    _ = ∑ x, R x * val (res x) := by
      apply sum_congr rfl
      intro x _
      rw [chi, ← prod_coe_sort S (fun i => sign (x i))]
    _ = ∑ v : S → Bool, (∑ x, if res x = v then R x else 0) * val v := by
      simp only [sum_mul]
      rw [sum_comm]
      simp [ite_mul]
    _ = (1/2:ℝ)^S.card * ∏ _i : S, ∑ b : Bool, sign b := by
      rw [Fintype.prod_sum (κ := fun _ : S => Bool) (fun _ : S => sign)]
      simp only [fiber,mul_sum,val]
    _ = _ := by
      by_cases h : S = ∅
      · simp [h]
      · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
        rw [if_neg h, prod_eq_zero (mem_univ (⟨i,hi⟩ : S)), mul_zero]
        norm_num [sign]

theorem kernel_one {R : Fn ι} {W k : ℕ} {φ : ℤ → ℝ}
    (hs : Smooth W k φ) (hm : Match R (2*(2*k+W))) (x : Bits ι) :
    K φ R (fun _ => 1) x = 1 := by
  unfold K corr
  simp only [mul_one]
  rw [sum_eq_single (∅ : Finset ι)]
  · rw [moment hm ∅ (by simp), card_empty, hs.plateau 0 (Nat.zero_le k)]
    simp [chi]
  · intro S _ hn
    by_cases h : 2*k < S.card
    · rw [hs.vanish _ h, zero_mul, zero_mul]
    · rw [moment hm S (by omega), if_neg hn, mul_zero, zero_mul]
  · simp

theorem gap_diff {R T F : Fn ι} {W k : ℕ} {φ : ℤ → ℝ}
    (hs : Smooth W k φ) (hr : Match R (2*(2*k+W))) (ht : Match T (2*(2*k+W))) :
    gap φ R T F (fun x => 1 - F x) - gap φ T R F (fun x => 1 - F x) =
      (∑ x, R x * F x) - ∑ x, T x * F x := by
  have one (A B : Fn ι) (hb : Match B (2*(2*k+W))) :
      gap φ A B F (fun x => 1 - F x) =
        (∑ x, A x * F x) - ∑ x, A x * F x * K φ B F x := by
    rw [gap, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have sub : K φ B (fun y => 1 - F y) x = K φ B (fun _ => 1) x - K φ B F x := by
      simp only [K,corr,mul_sub,sub_mul,sum_sub_distrib]
    rw [sub, kernel_one hs hb, mul_sub, mul_one]
  have sym : (∑ x, R x * F x * K φ T F x) = ∑ x, T x * F x * K φ R F x :=
    ReviewBridge.kernel_symmetric (fun j => φ j) R T F F
  rw [one R T ht, one T R hr, sym]
  ring

#print axioms match_Q
#print axioms gap_diff
end
end CircuitTransfer
