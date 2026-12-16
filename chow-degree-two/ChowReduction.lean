import ChowTargets
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A maximal system with distinct sign sums separated by more than two
gives a low-dimensional ternary matrix and a small residual. -/
namespace Chow
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def separated (a : ι → ℝ) (J : Finset ι) : Prop :=
  ∀ c : ι → ℤ, (∀ i ∈ J, |c i| ≤ 1) →
    |∑ i ∈ J, (c i : ℝ) * a i| ≤ 1 → ∀ i ∈ J, c i = 0

private def halfDiff (x y : Bool) : ℤ :=
  if x = y then 0 else if x then 1 else -1

private theorem halfDiff_mul (x y : Bool) :
    2 * (halfDiff x y : ℝ) = bit x - bit y := by
  cases x <;> cases y <;> norm_num [bit, zi, halfDiff]

private theorem halfDiff_le (x y : Bool) : |halfDiff x y| ≤ 1 := by
  cases x <;> cases y <;> norm_num [halfDiff]

private theorem halfDiff_zero (x y : Bool) (h : halfDiff x y = 0) : x = y := by
  cases x <;> cases y <;> simp_all [halfDiff]

/-- On the unit slab, all coordinates on J are determined by those off J. -/
private theorem determined {a : ι → ℝ} {J : Finset ι} (hJ : separated a J)
    {x y : Cube ι} (hx : |lin a x| ≤ 1) (hy : |lin a y| ≤ 1)
    (hxy : ∀ i ∉ J, x i = y i) : x = y := by
  let c := fun i => halfDiff (x i) (y i)
  have eq : 2 * ∑ i ∈ J, (c i : ℝ) * a i = lin a x - lin a y := by
    rw [sum_subset (subset_univ J) (fun i _ h => by simp [c,halfDiff,hxy i h]),
        mul_sum, lin, lin, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, halfDiff_mul]
    ring
  have he : |∑ i ∈ J, (c i : ℝ) * a i| ≤ 1 := by
    rw [abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    obtain ⟨hl',hu'⟩ := abs_le.mp hy
    constructor <;> linarith
  funext i
  by_cases hi : i ∈ J
  · exact halfDiff_zero _ _ (hJ c (fun j _ => halfDiff_le _ _) he i hi)
  · exact hxy i hi

private theorem size_bound {a : ι → ℝ} {J : Finset ι} {L : ℕ} (hJ : separated a J)
    (h : err L ≤ prob (fun x => |lin a x| ≤ 1)) : J.card ≤ L := by
  classical
  let G := univ.filter (fun x : Cube ι => |lin a x| ≤ 1)
  let F : G → Cube ↥(Jᶜ : Finset ι) := fun x i => x.val i.val
  have inj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply determined hJ (mem_filter.mp x.property).2 (mem_filter.mp y.property).2
    exact fun i hi => congrFun he ⟨i, mem_compl.mpr hi⟩
  have card : (G.card : ℝ) ≤ (2:ℝ)^(Jᶜ : Finset ι).card := by
    have hc := Fintype.card_le_of_injective F inj
    simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
    exact_mod_cast hc
  have eq : prob (fun x => |lin a x| ≤ 1) = (G.card : ℝ) / (2:ℝ)^Fintype.card ι := by
    simp [prob,avg,G,Cube]
  rw [eq, err, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) (Jᶜ : Finset ι).card)
  rw [← pow_add, card_add_card_compl, mul_comm ((2:ℝ)^L)]
  exact h.trans (mul_le_mul_of_nonneg_right card (by positivity))

private theorem maximal (a : ι → ℝ) :
    ∃ J : Finset ι, separated a J ∧ (∀ i ∈ J, 1 < |a i|) ∧
      ∀ i ∉ J, 1 < |a i| → ¬ separated a (insert i J) := by
  classical
  let C := (univ.filter (fun i => 1 < |a i|)).powerset.filter (separated a)
  have he : C.Nonempty := ⟨∅, by simp [C,separated]⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image C card he
  obtain ⟨hs,hsep⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hs
  refine ⟨J,hsep,fun i hi => (mem_filter.mp (hsub hi)).2,?_⟩
  intro i hi hbig h'
  have he' : insert i J ∈ C := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨mem_univ _,hbig⟩) hsub),h'⟩
  have hcontra := hmax _ he'
  rw [card_insert_of_notMem hi] at hcontra
  omega

omit [Fintype ι] in
/-- Adding an outside large coefficient violates separation. A witness has
coefficient +1 or -1 at the new index, so it leaves an error of at most one. -/
private theorem approximate {a : ι → ℝ} {J : Finset ι} {i : ι}
    (hJ : separated a J) (hi : i ∉ J) (hn : ¬ separated a (insert i J)) :
    ∃ c : ι → ℤ, (∀ j ∈ J, |c j| ≤ 1) ∧ |a i - ∑ j ∈ J, (c j : ℝ) * a j| ≤ 1 := by
  unfold separated at hn
  push_neg at hn
  obtain ⟨c,hc,he,j,hj,hne⟩ := hn
  rw [sum_insert hi] at he
  have hb : ∀ k ∈ J, |c k| ≤ 1 := fun k hk => hc k (mem_insert_of_mem hk)
  have hnz : c i ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero,zero_mul,zero_add] at he
    rcases mem_insert.mp hj with rfl | hh
    · exact hne hz
    · exact hne (hJ c hb he j hh)
  have hci := abs_le.mp (hc i (mem_insert_self _ _))
  have signs : c i = -1 ∨ c i = 1 := by omega
  rcases signs with hneg|hpos
  · refine ⟨c,hb,?_⟩
    rw [hneg, Int.cast_neg,Int.cast_one,neg_one_mul,neg_add_eq_sub,abs_sub_comm] at he
    exact he
  · refine ⟨fun j => -c j,fun k hk => by simpa using hb k hk,?_⟩
    rw [hpos, Int.cast_one,one_mul] at he
    simpa only [Int.cast_neg,neg_mul,sum_neg_distrib,sub_neg_eq_add] using he

omit [Fintype ι] in
private theorem choose_row {a : ι → ℝ} {J : Finset ι}
    (hJ : separated a J) (hb : ∀ i ∈ J, 1 < |a i|)
    (hn : ∀ i ∉ J, 1 < |a i| → ¬ separated a (insert i J)) (i : ι) :
    ∃ c : ι → ℤ, (i ∈ J → ∀ j ∈ J, c j = if i = j then 1 else 0) ∧
      (∀ j ∈ J, |c j| ≤ 1) ∧
      (∀ j ∈ J, (c j : ℝ)^2 ≤ min ((a i)^2) 1) ∧
      (a i - ∑ j ∈ J, (c j : ℝ) * a j)^2 ≤ min ((a i)^2) 1 := by
  by_cases small : |a i| ≤ 1
  · have hi : i ∉ J := fun h => (hb i h).not_ge small
    rw [min_eq_left ((sq_le_one_iff_abs_le_one _).mpr small)]
    exact ⟨fun _ => 0, by simp [hi, sq_nonneg]⟩
  have large : 1 < |a i| := lt_of_not_ge small
  have low : 1 ≤ (a i)^2 := le_of_not_ge (mt (sq_le_one_iff_abs_le_one _).mp small)
  rw [min_eq_right low]
  by_cases hi : i ∈ J
  · refine ⟨fun j => if i = j then 1 else 0, fun _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro j _
      by_cases h : i = j <;> simp [h]
    · intro j _
      by_cases h : i = j <;> simp [h]
    · simp [ite_mul, hi]
  obtain ⟨c,hc,he⟩ := approximate hJ hi (hn i hi large)
  refine ⟨c,fun h => (hi h).elim,hc,?_,(sq_le_one_iff_abs_le_one _).mpr he⟩
  intro j hj
  apply (sq_le_one_iff_abs_le_one _).mpr
  exact_mod_cast hc j hj

omit [DecidableEq ι] in
private theorem split_lin {d : ℕ} (a : ι → ℝ) (B : Matrix ι (Fin d) ℤ) (v : Row d)
    (x : Cube ι) :
    lin a x = lin (fun i => a i - liftW B v i) x + eval (view B x) v := by
  have eq : eval (view B x) v = ∑ i, liftW B v i * bit (x i) := by
    simp only [eval,view,liftW,bit,Int.cast_sum,Int.cast_mul,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [eq, lin, lin, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem reduction : Reduction := by
  intro ι _ _ a L _ hprob he
  obtain ⟨J,hJ,hb,hn⟩ := maximal a
  let c := fun i => (choose_row hJ hb hn i).choose
  have hc (i : ι) :
      (i ∈ J → ∀ j ∈ J, c i j = if i = j then 1 else 0) ∧
      (∀ j ∈ J, |c i j| ≤ 1) ∧
      (∀ j ∈ J, (c i j : ℝ)^2 ≤ min ((a i)^2) 1) ∧
      (a i - ∑ j ∈ J, (c i j : ℝ) * a j)^2 ≤ min ((a i)^2) 1 :=
    (choose_row hJ hb hn i).choose_spec
  let e : Fin J.card ≃ ↥J := J.equivFin.symm
  let B : Matrix ι (Fin J.card) ℤ := Matrix.of (fun i j => c i (e j))
  let v : Row J.card := fun j => a (e j)
  refine ⟨J.card,B,v,fun i => a i - liftW B v i,size_bound hJ hprob,?_,?_,?_,split_lin a B v⟩
  · intro j
    refine ⟨(e j).val,?_⟩
    intro k
    change c (e j) (e k) = _
    rw [(hc _).1 (e j).property _ (e k).property]
    simp
  · constructor
    · exact fun i j => (hc i).2.1 _ (e j).property
    · intro j
      refine le_trans (sum_le_sum ?_) he
      exact fun i _ => (hc i).2.2.1 _ (e j).property
  · unfold energy
    refine le_trans (sum_le_sum ?_) he
    intro i _
    have eq : liftW B v i = ∑ j ∈ J, (c i j : ℝ) * a j := by
      exact (e.sum_comp (fun j => (c i j : ℝ) * a j)).trans
        (Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => (c i j : ℝ) * a j)).symm
    simp only [eq]
    exact (hc i).2.2.2

#print axioms reduction

end
end Chow
