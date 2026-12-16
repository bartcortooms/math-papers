import DLBase
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The three-point restriction law and a weighted counting lemma for switching.
A record stores a position and two bits for each star replaced. -/
namespace DL
noncomputable section
open Finset

variable {α : Type} [Fintype α] {w : ℕ}

private theorem half_mass (hw : 1 ≤ w) (p : ℝ) (hp : 0 < p ∧ p < 1) (b : Bool) :
    min p (1-p) / 2 ≤ rm (1/(128*(w:ℝ))) p (some b) := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have h0 : 0 ≤ min p (1-p) := le_min hp.1.le (sub_nonneg.mpr hp.2.le)
  have hc : (1:ℝ) / (128*w) ≤ 1/2 :=
    (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
  have hm : min p (1-p) ≤ bm p b := by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  rw [rm,star]
  linarith only [hm,mul_le_mul_of_nonneg_right hc h0]

theorem rm_nonneg (hw : 1 ≤ w) (p : ℝ) (hp : 0 < p ∧ p < 1) (x : Option Bool) :
    0 ≤ rm (1/(128*(w:ℝ))) p x := by
  have h0 : 0 ≤ min p (1-p) := le_min hp.1.le (sub_nonneg.mpr hp.2.le)
  cases x with
  | none => rw [rm,star]; positivity
  | some b => exact (div_nonneg h0 (by norm_num : (0:ℝ) ≤ 2)).trans (half_mass hw p hp b)

theorem rm_ratio (hw : 1 ≤ w) (p : ℝ) (hp : 0 < p ∧ p < 1) (x : Option Bool) (hx : x ≠ none) :
    rm (1/(128*(w:ℝ))) p none ≤ (1/(32*(w:ℝ))) * rm (1/(128*(w:ℝ))) p x := by
  cases x with
  | none => exact (hx rfl).elim
  | some b =>
    calc
      _ = (1/(32*(w:ℝ))) * (min p (1-p) / 2) := by rw [rm,star]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (half_mass hw p hp b) (by positivity)

theorem rlaw_nonneg (hw : 1 ≤ w) (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (r : Res α) :
    0 ≤ rlaw (1/(128*(w:ℝ))) p r :=
  prod_nonneg fun i _ => rm_nonneg hw _ (hp i) (r i)

variable [DecidableEq α]

theorem rlaw_total (ρ : ℝ) (p : α → ℝ) : ∑ r : Res α, rlaw ρ p r = 1 := by
  unfold rlaw
  rw [← Fintype.prod_sum (κ := fun _ : α => Option Bool) (fun i b => rm ρ (p i) b)]
  apply prod_eq_one
  intro i _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [rm,bm,if_true,Bool.false_eq_true,if_false]
  ring

theorem rlaw_le_fixed (hw : 1 ≤ w) (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (r out : Res α) (S : Finset α)
    (hS : ∀ i ∈ S, r i = none ∧ out i ≠ none)
    (hO : ∀ i ∉ S, out i = r i) :
    rlaw (1/(128*(w:ℝ))) p r ≤ (1/(32*(w:ℝ)))^S.card * rlaw (1/(128*(w:ℝ))) p out := by
  let c : α → ℝ := fun i => if i ∈ S then 1/(32*(w:ℝ)) else 1
  have hc : (∏ i, c i) = (1/(32*(w:ℝ)))^S.card := by
    rw [← prod_subset (subset_univ S) (fun i _ h => if_neg h)]
    simp
  rw [← hc,rlaw,rlaw,← prod_mul_distrib]
  apply prod_le_prod (fun i _ => rm_nonneg hw _ (hp i) _)
  intro i _
  by_cases hi : i ∈ S
  · rw [(hS i hi).1, show c i = 1/(32*(w:ℝ)) from if_pos hi]
    exact rm_ratio hw _ (hp i) _ (hS i hi).2
  · simp [c,hi,hO i hi]

private def records (w l : ℕ) : Finset (List (Fin w × Bool × Bool)) :=
  univ.image (List.ofFn : (Fin l → Fin w × Bool × Bool) → List (Fin w × Bool × Bool))

private theorem records_mem {l : ℕ} (a : List (Fin w × Bool × Bool)) (ha : a.length = l) :
    a ∈ records w l := by
  subst l
  exact mem_image.mpr ⟨a.get, mem_univ _, List.ofFn_get _⟩

private theorem records_card (w l : ℕ) : ((records w l).card : ℝ) ≤ (4*(w:ℝ))^l := by
  have HC : (records w l).card ≤ (4*w)^l := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    norm_num [mul_comm]
  exact_mod_cast HC

private theorem geometric (n : ℕ) : (∑ l ∈ range n, (1/4:ℝ)^l) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith

/-- Count by number of stars changed, keeping the complete record.  The
output restriction can be counted against its full product-law weight. -/
theorem aggregate (hw : 1 ≤ w) (p : α → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (E : Res α → Res α) (code : Res α → List (Fin w × Bool × Bool)) (L : Res α → ℕ)
    (hlen : ∀ r, (code r).length = L r)
    (hinj : ∀ r t, E r = E t → code r = code t → r = t)
    (hwt : ∀ r, rlaw (1/(128*(w:ℝ))) p r ≤
      (1/(32*(w:ℝ)))^(L r) * rlaw (1/(128*(w:ℝ))) p (E r)) :
    (∑ r, rlaw (1/(128*(w:ℝ))) p r * (2:ℝ)^(L r)) ≤ 2 := by
  let μ := rlaw (1/(128*(w:ℝ))) p
  let F := fun r => (E r, code r)
  have HI : Function.Injective F := by
    intro r t h
    exact hinj r t (congrArg Prod.fst h) (congrArg Prod.snd h)
  let N := (∑ r, L r) + 1
  have hN : ∀ r ∈ univ, L r ∈ range N := by
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le (single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hr))
  rw [← sum_fiberwise_of_maps_to hN]
  refine le_trans ?_ (geometric N)
  apply sum_le_sum
  intro l _
  let U := univ.filter (fun r => L r = l)
  have sub : U.image F ⊆ univ ×ˢ records w l := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _, records_mem (code r) ((hlen r).trans (mem_filter.mp hr).2)⟩
  have mass : (∑ r ∈ U, μ (E r)) ≤ (4*(w:ℝ))^l := by
    calc
      _ = ∑ z ∈ U.image F, μ z.1 := by rw [sum_image HI.injOn]
      _ ≤ ∑ z ∈ univ ×ˢ records w l, μ z.1 :=
        sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => rlaw_nonneg hw p hp z.1)
      _ = ((records w l).card : ℝ) := by
        rw [sum_product]
        simp only [sum_const,nsmul_eq_mul,← mul_sum,μ,rlaw_total,mul_one]
      _ ≤ _ := records_card _ _
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  calc
    _ ≤ ∑ r ∈ U, ((1/(32*(w:ℝ)))*2)^l * μ (E r) := by
      apply sum_le_sum
      intro r hr
      have hl := (mem_filter.mp hr).2
      rw [← hl, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hwt r) (by positivity)
    _ ≤ ((1/(32*(w:ℝ)))*2)^l * (4*(w:ℝ))^l := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring

end
end DL
