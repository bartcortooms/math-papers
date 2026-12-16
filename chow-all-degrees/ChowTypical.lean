import ChowInterfaces
import ChowBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A union bound gives simultaneous control of the residual and all frame
scores. Any strict majority of cube points contains an edge in each direction,
so its image spans whenever the matrix has all the basis rows. -/
namespace Chow
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem bad_union (A : Cube ι → Prop) (E : Fin d → Cube ι → Prop)
    (c : ℝ) (ha : prob A ≤ c) (he : ∀ j, prob (E j) ≤ c) :
    prob (fun x => A x ∨ ∃ j, E j x) ≤ ((d:ℝ)+1) * c := by
  calc
    _ ≤ prob A + ∑ j, prob (E j) := by
      unfold prob avg
      rw [← sum_div, sum_comm (s := (univ : Finset (Fin d))), ← add_div, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro x _
      have hnn : ∀ j ∈ (univ : Finset (Fin d)), 0 ≤ if E j x then (1:ℝ) else 0 :=
        fun _ _ => by split <;> norm_num
      have hs := sum_nonneg hnn
      by_cases h : A x
      · simp [h]
      · by_cases hh : ∃ j, E j x
        · obtain ⟨j,hj⟩ := hh
          have hr := single_le_sum hnn (mem_univ j)
          simpa [h,hj,show ∃ j, E j x from ⟨j,hj⟩] using hr
        · simp [h,hh]
    _ ≤ c + ∑ _j : Fin d, c := add_le_add ha (sum_le_sum fun j _ => he j)
    _ = _ := by simp [add_mul,add_comm]

private theorem pair_exists (bad : Cube ι → Prop) (hb : prob bad < 1 / 2)
    (e : Cube ι ≃ Cube ι) : ∃ x, ¬bad x ∧ ¬bad (e x) := by
  by_contra h
  let f := fun x => if bad x then (1:ℝ) else 0
  have cov (x : Cube ι) : 1 ≤ f x + f (e x) := by
    by_cases h0 : bad x
    · simp [f,h0]
      split <;> norm_num
    · have h1 : bad (e x) := by_contra fun hh => h ⟨x,h0,hh⟩
      simp [f,h0,h1]
  have hs := sum_le_sum (s := univ) (fun x _ => cov x)
  rw [sum_add_distrib,e.sum_comp f,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have ht : (0:ℝ) < Fintype.card (Cube ι) := by positivity
  change (∑ x, f x) / _ < _ at hb
  rw [div_lt_iff₀ ht] at hb
  linarith

theorem span_majority (B : Matrix ι (Fin d) ℤ) (hb : basisRows B)
    (bad : Cube ι → Prop) (hm : prob bad < 1/2) (S : Finset (Vec d))
    (hS : ∀ x, ¬bad x → view B x ∈ S) : spans S := by
  intro v hv
  funext j
  obtain ⟨i,hi⟩ := hb j
  let flip := fun (x : Cube ι) (k : ι) => if k = i then !(x k) else x k
  have inv : Function.Involutive flip := by
    intro x
    funext k
    by_cases hk : k = i <;> simp [flip,hk]
  obtain ⟨x,hx,hx'⟩ := pair_exists bad hm (show Cube ι ≃ Cube ι from ⟨flip,flip,inv,inv⟩)
  have he : lin (liftW B v) x - lin (liftW B v) (flip x) = 0 := by
    rw [lin_liftW,lin_liftW,hv _ (hS x hx),hv _ (hS (flip x) hx'),sub_self]
  unfold lin at he
  rw [← sum_sub_distrib,sum_eq_single i] at he
  · have hi' : liftW B v i = v j := by simp [liftW,hi]
    rw [hi'] at he
    change v j = 0
    cases hxbit : x i <;> simp [flip,bit,zi,hxbit] at he <;> linarith
  · intro k _ hki
    simp [flip,hki]
  · simp

private theorem union_cost (L d : ℕ) (hl : 1000 ≤ L) (hd : d ≤ L) :
    ((d:ℝ)+1) * (1/(L:ℝ)^(2000*L)) ≤ 1/(L:ℝ)^(1000*L) ∧
    1/(L:ℝ)^(1000*L) ≤ err L / 2 ∧ err L / 2 < 1/2 := by
  have hL : (1000:ℝ) ≤ L := by exact_mod_cast hl
  have hl' : 0 < (L:ℝ) := by linarith
  have hge : 1 ≤ (L:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ L := by exact_mod_cast hd
  refine ⟨?_,?_,?_⟩
  · have hs : (d:ℝ)+1 ≤ (L:ℝ)^(1000*L) := by
      refine le_trans (b := (L:ℝ)^2) ?_ (pow_le_pow_right₀ hge (by omega))
      nlinarith
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show 2000*L = 1000*L+1000*L by omega,pow_add]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · rw [err, div_div, ← pow_succ]
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ L) _).trans
      (pow_le_pow_right₀ hge (by omega))
  · apply div_lt_div_of_pos_right _ (by norm_num)
    exact (div_lt_one (by positivity : 0 < (2:ℝ)^L)).mpr
      (one_lt_pow₀ (by norm_num) (by omega))

theorem residual_cost (L : ℕ) (hl : 1000 ≤ L) :
    (2:ℝ)^(10*L) * (L:ℝ)^4 + 1 ≤ (2:ℝ)^(20*L) := by
  have ha : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  calc
    _ ≤ (2:ℝ)^(10*L) * ((2:ℝ)^L)^4 + 1 := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 4)
        (by positivity)) _
    _ = (2:ℝ)^(14*L) + 1 := by rw [← pow_mul,← pow_add,show 10*L+L*4 = 14*L by omega]
    _ ≤ (2:ℝ)^(14*L+1) := by
      rw [pow_succ]
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 14*L)]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem typical : Tail → Typical := by
  intro htail ι _ _ L d B V r hl hd hb hr hv
  have hpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let A := fun x => (2:ℝ)^(10*L) * (L:ℝ)^4 < |lin r x|
  let E := fun j x => (L:ℝ)^9 < |eval (view B x) (V j)|
  let bad := fun x => A x ∨ ∃ j, E j x
  let S := (univ.filter (fun x => ¬bad x)).image (view B)
  have ha : prob A ≤ 1/(L:ℝ)^(2000*L) := by
    apply htail ι r L ((2:ℝ)^(10*L)) hl (by positivity)
    rwa [← pow_mul,show 10*L*2 = 20*L by omega]
  have he (j) : prob (E j) ≤ 1/(L:ℝ)^(2000*L) := by
    have e := htail ι (liftW B (V j)) L ((L:ℝ)^5) hl (by positivity)
      (by rw [← pow_mul]; exact hv j)
    simp only [← pow_add,lin_liftW] at e
    exact e
  obtain ⟨c₁,c₂,c₃⟩ := union_cost L d hl hd
  have hbad : prob bad ≤ 1/(L:ℝ)^(1000*L) := (bad_union A E _ ha he).trans c₁
  have hS (x) (hx : ¬bad x) : view B x ∈ S :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x,hx⟩)
  refine ⟨S,bad,span_majority B hb bad ((hbad.trans c₂).trans_lt c₃) S hS,?_,
    hbad,hbad.trans c₂,?_⟩
  · intro y hy j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact le_of_not_gt (fun h => (mem_filter.mp hx).2 (Or.inr ⟨j,h⟩))
  · intro x hx
    refine ⟨hS x hx, le_trans ?_ (residual_cost L hl)⟩
    exact add_le_add_left (le_of_not_gt (fun h => hx (Or.inl h))) _

#print axioms typical
end
end Chow
