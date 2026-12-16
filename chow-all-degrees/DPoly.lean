import DPolyTarget
import HierarchyBessel

/-! Polynomial arithmetic on the sign cube and Fourier expansion. -/
namespace Chow.Deg
noncomputable section
open Finset

variable {ι : Type} {d e : ℕ} {p q : Cube ι → ℝ}

theorem Poly.mono (hp : Poly d p) (h : d ≤ e) : Poly e p := by
  induction hp with
  | zero => exact Poly.zero
  | term S hS => exact Poly.term S (hS.trans h)
  | add _ _ hp hq => exact hp.add hq
  | scale a _ hp => exact hp.scale a

theorem Poly.sub (hp : Poly d p) (hq : Poly d q) :
    Poly d (fun x => p x - q x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hp.add (hq.scale (-1))

theorem Poly.const (d : ℕ) (c : ℝ) : Poly (ι := ι) d (fun _ => c) := by
  simpa [chi] using Poly.scale c (Poly.term (ι := ι) ∅ (Nat.zero_le d))

theorem Poly.sum {α : Type} (s : Finset α) (f : α → Cube ι → ℝ)
    (hf : ∀ i ∈ s, Poly d (f i)) : Poly d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Poly.zero (ι := ι) (d := d))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem chi_hierarchy (S : Finset ι) : chi S = Hierarchy.chi S := by
  funext x
  refine prod_congr rfl fun j _ => ?_
  cases h : x j <;> simp [bit, zi, Hierarchy.bit]

variable [DecidableEq ι]

private theorem mul_term (S T : Finset ι) (hs : S.card ≤ d) (ht : T.card ≤ e) :
    Poly (d+e) (fun x => chi S x * chi T x) := by
  let A := S ∩ T
  have hd : Disjoint (S \ A) (T \ A) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1, (mem_sdiff.mp hj).1⟩)
  have he : (fun x => chi S x * chi T x) = chi ((S \ A) ∪ (T \ A)) := by
    funext x
    have hh : (∏ i ∈ A, bit (x i)) * (∏ i ∈ A, bit (x i)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun i _ => ?_
      cases h : x i <;> simp [bit, zi]
    unfold chi
    rw [prod_union hd, ← prod_sdiff (show A ⊆ S from inter_subset_left),
      ← prod_sdiff (show A ⊆ T from inter_subset_right), mul_mul_mul_comm, hh, mul_one]
  rw [he]
  exact Poly.term _ ((card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card sdiff_subset).trans hs) ((card_le_card sdiff_subset).trans ht)))

theorem Poly.mul (hp : Poly d p) (hq : Poly e q) :
    Poly (d+e) (fun x => p x * q x) := by
  induction hp with
  | zero => simpa only [zero_mul] using (Poly.zero (ι := ι) (d := d+e))
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂
  | scale a _ h =>
    simp only [mul_assoc]
    exact h.scale a
  | term S hs =>
    induction hq with
    | zero => simpa only [mul_zero] using (Poly.zero (ι := ι) (d := d+e))
    | term T ht => exact mul_term S T hs ht
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
    | scale a _ h =>
      simp only [mul_left_comm (chi S _) a]
      exact h.scale a

variable [Fintype ι]

theorem mom_chi (S T : Finset ι) : mom (chi S) T = if S = T then 1 else 0 := by
  unfold mom
  rw [chi_hierarchy S, chi_hierarchy T]
  exact Hierarchy.orthogonal S T

theorem mom_add (p q : Cube ι → ℝ) (S : Finset ι) :
    mom (fun x => p x + q x) S = mom p S + mom q S := by
  simp only [mom, avg, add_mul, sum_add_distrib, add_div]

theorem mom_scale (a : ℝ) (p : Cube ι → ℝ) (S : Finset ι) :
    mom (fun x => a * p x) S = a * mom p S := by
  simp only [mom, avg, mul_assoc, ← mul_sum, mul_div_assoc]

theorem Poly.out (hp : Poly d p) (S : Finset ι) (h : d < S.card) : mom p S = 0 := by
  induction hp with
  | zero => simp [mom, avg]
  | term T hT =>
    have hne : T ≠ S := fun he => (not_le_of_gt h) (he ▸ hT)
    rw [mom_chi, if_neg hne]
  | add _ _ h₁ h₂ => rw [mom_add, h₁, h₂, add_zero]
  | scale a _ ih => rw [mom_scale, ih, mul_zero]

theorem Poly.expand (hp : Poly d p) : p = expansion (mom p) := by
  induction hp with
  | zero => funext x; simp [mom, avg, expansion]
  | term T _ => funext x; simp [expansion, mom_chi]
  | @add p q _ _ hp hq =>
    funext x
    simp only [expansion, mom_add, add_mul, sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun hp x) (congrFun hq x)
  | @scale a p _ hp =>
    funext x
    simp only [expansion, mom_scale, mul_assoc, ← mul_sum]
    exact congrArg (a * ·) (congrFun hp x)

theorem expansion_pair (a : Finset ι → ℝ) (p : Cube ι → ℝ) :
    avg (fun x => p x * expansion a x) = ∑ S, a S * mom p S := by
  unfold avg
  simp only [expansion, mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  simp only [mom, avg, sum_div, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem mom_expansion (a : Finset ι → ℝ) (S : Finset ι) : mom (expansion a) S = a S := by
  rw [mom, show (fun x => expansion a x * chi S x) = (fun x => chi S x * expansion a x)
    from funext fun _ => mul_comm _ _, expansion_pair]
  simp [mom_chi]

theorem ms_expansion (a : Finset ι → ℝ) : ms (expansion a) = ∑ S, (a S)^2 := by
  simp only [ms, sq, expansion_pair, mom_expansion]

end
end Chow.Deg
