import WFourier
import Mathlib.Tactic.Linarith

/-!
The signed shift kernel is diagonal in the Walsh basis. Its multiplier
on U vanishes at mode k whenever fewer than k coordinates of U are free.
-/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W k : ℕ}

theorem ker_chi (G : Grid W) (k : ℕ) (R : Finset ι) (z : Bits ι) (U : Finset ι) :
    (∑ v, ker G k R z v * chi U v) = cm G k R z U := by
  simp only [ker, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, law_chi, cm, mon]

theorem part_expansion (G : Grid W) (k : ℕ) (g : Fn ι) (x : Bits ι)
    (R : Finset ι) (z : Bits ι) :
    part G k g x R z = ∑ U, (hat g U * cm G k R z U) * chi U x := by
  unfold part
  simp_rw [← inversion g, chi_shift, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← ker_chi, mul_sum, sum_mul]
  apply sum_congr rfl
  intro v _
  ring

omit [Fintype ι] in
theorem mon_inter (R : Finset ι) (z : Bits ι) (t : ℝ) (U : Finset ι) :
    mon R z t U = ∏ i ∈ U ∩ R, (t + sign (z i)/2) := by
  have outside : ∀ i ∈ U, i ∉ U ∩ R → mix R z t i = 1 :=
    fun _ hi h => if_neg (fun hR => h (mem_inter.mpr ⟨hi,hR⟩))
  rw [mon, ← prod_subset inter_subset_left outside]
  exact prod_congr rfl fun _ h => if_pos (mem_inter.mp h).2

omit [Fintype ι] in
theorem cm_zero (van : GridVanish) (G : Grid W) (hk : k ≤ W) (R : Finset ι)
    (z : Bits ι) (U : Finset ι) (hc : (U ∩ R).card < k) : cm G k R z U = 0 := by
  let E := U ∩ R
  let c (V : Finset ι) := ∏ i ∈ E \ V, sign (z i) / 2
  have expand (t : ℝ) : mon R z t U = ∑ V ∈ E.powerset, t^V.card * c V := by
    rw [mon_inter]
    simpa only [prod_const,c] using prod_add (fun _ => t) (fun i => sign (z i) / 2) E
  simp only [cm, expand, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro V hv
  have small := (card_le_card (mem_powerset.mp hv)).trans_lt hc
  rw [← sum_mul, van G hk small, zero_mul]

private theorem node_law_nn (G : Grid W) (R : Finset ι) (z : Bits ι)
    (s : Fin G.size) (v : Bits ι) : 0 ≤ law (mix R z (G.node s)) v := by
  apply prod_nonneg
  intro i _
  apply div_nonneg _ (by norm_num)
  obtain ⟨lo,hi⟩ := abs_le.mp (G.small s)
  unfold mix sign
  split_ifs <;> linarith

theorem ker_le (G : Grid W) (hk : k ≤ W) (R : Finset ι) (z : Bits ι) :
    (∑ v, |ker G k R z v|) ≤ 2 := by
  unfold ker
  refine (sum_le_sum (fun v _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  apply le_trans _ (G.norm k hk)
  apply sum_le_sum
  intro s _
  simp only [abs_mul, fun v => abs_of_nonneg (node_law_nn G R z s v),
    ← mul_sum, law_total, mul_one, le_refl]

theorem cm_le (G : Grid W) (hk : k ≤ W) (R : Finset ι) (z : Bits ι) (U : Finset ι) :
    |cm G k R z U| ≤ 2 := by
  have unit : ∀ b : Bool, |sign b| = 1 := by intro b; cases b <;> simp [sign]
  rw [← ker_chi]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, chi, abs_prod, unit, prod_const_one, mul_one]
  exact ker_le G hk R z

#print axioms part_expansion
#print axioms cm_zero
#print axioms cm_le
#print axioms ker_le

end
end Witness
