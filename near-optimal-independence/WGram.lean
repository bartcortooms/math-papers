import WFourier

/-!
Use the prescribed cylinder masses to compute products on short sets.
Thus the Walsh characters through degree W retain their Gram matrix.
-/
namespace Witness
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ} {P : Fn ι}

private theorem product_on {q : ℕ} (hP : Match P q) (S : Finset ι) (hs : S.card ≤ q)
    (g : ι → Bool → ℝ) :
    (∑ x, P x * ∏ i ∈ S, g i (x i)) = ∏ i ∈ S, ((1/2:ℝ) * ∑ b, g i b) := by
  let res (x : Bits ι) : S → Bool := fun i => x i
  let val (v : S → Bool) := ∏ i : S, g i (v i)
  have fiber (v : S → Bool) :
      (∑ x, if res x = v then P x else 0) = (1/2:ℝ)^S.card := by
    let z : Bits ι := fun i => if h : i ∈ S then v ⟨i,h⟩ else false
    have same (x : Bits ι) : (∀ i ∈ S, x i = z i) ↔ res x = v := by
      constructor
      · intro eq
        funext i
        simpa only [res,z,dif_pos i.property] using eq i i.property
      · intro eq i hi
        simpa only [res,z,dif_pos hi] using congrFun eq ⟨i,hi⟩
    simpa only [same] using hP S hs z
  calc
    _ = ∑ x, P x * val (res x) := by
      apply sum_congr rfl
      intro x _
      rw [← prod_coe_sort S (fun i => g i (x i))]
    _ = ∑ v : S → Bool, (∑ x, if res x = v then P x else 0) * val v := by
      simp only [sum_mul]
      rw [sum_comm]
      simp [ite_mul]
    _ = (1/2:ℝ)^S.card * ∏ i : S, ∑ b, g i b := by
      rw [Fintype.prod_sum (κ := fun _ : S => Bool) (fun i : S => g i)]
      simp only [fiber,mul_sum,val]
    _ = _ := by
      rw [prod_coe_sort S (fun i => ∑ b, g i b),prod_mul_distrib,prod_const]

private theorem character_pair (hP : Match P (2*W)) {U V : Finset ι}
    (hu : U.card ≤ W) (hv : V.card ≤ W) :
    (∑ x, P x * (chi U x * chi V x)) = if U = V then 1 else 0 := by
  let a := fun (T : Finset ι) (i : ι) (b : Bool) => if i ∈ T then sign b else 1
  let g := fun i b => a U i b * a V i b
  have extend (x : Bits ι) (T : Finset ι) (sub : T ⊆ U ∪ V) :
      chi T x = ∏ i ∈ U ∪ V, a T i (x i) := by
    rw [← prod_subset sub (fun i _ h => by simp [a,h])]
    exact prod_congr rfl fun i hi => by simp [a,hi]
  have joint (x : Bits ι) : chi U x * chi V x = ∏ i ∈ U ∪ V, g i (x i) := by
    rw [extend x U subset_union_left,extend x V subset_union_right,← prod_mul_distrib]
  have hs : (U ∪ V).card ≤ 2*W := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hu hv)
  simp only [joint]
  rw [product_on hP _ hs g]
  by_cases eq : U = V
  · rw [if_pos eq]
    apply prod_eq_one
    intro i hi
    have mem : i ∈ V := by simpa [eq] using hi
    norm_num [g,a,eq,mem,sign]
  · rw [if_neg eq]
    have diff : ∃ i, ¬ (i ∈ U ↔ i ∈ V) := by
      by_contra! same
      exact eq (Finset.ext same)
    obtain ⟨i,hi⟩ := diff
    by_cases h : i ∈ U
    · have h' : i ∉ V := fun hv' => hi (iff_of_true h hv')
      exact prod_eq_zero (mem_union_left _ h) (by norm_num [g,a,h,h',sign])
    · have h' : i ∈ V := by by_contra hn; exact hi (iff_of_false h hn)
      exact prod_eq_zero (mem_union_right _ h') (by norm_num [g,a,h,h',sign])

theorem gram (hP : Match P (2*W)) (c : Finset ι → ℝ)
    (hc : ∀ U, W < U.card → c U = 0) :
    (∑ x, P x * (∑ U, c U * chi U x)^2) = ∑ U, (c U)^2 := by
  have terms (U V : Finset ι) :
      (∑ x, P x * (c U * chi U x * (c V * chi V x))) =
        if U = V then (c U)^2 else 0 := by
    by_cases hu : W < U.card
    · simp [hc U hu]
    by_cases hv : W < V.card
    · simp [hc V hv,show U ≠ V from fun h => hu (h.symm ▸ hv)]
    calc
      _ = c U * c V * ∑ x, P x * (chi U x * chi V x) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [character_pair hP (not_lt.mp hu) (not_lt.mp hv)]
        by_cases eq : U = V <;> simp [eq,sq]
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [sum_comm]
  simp [terms,sq]

#print axioms gram

end
end Witness
