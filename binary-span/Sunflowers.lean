import Hitting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The product bound, limited-independence hitting and the common-core corollary.
Logarithms use the indicated base-two conversion.
-/
namespace SharpSpan
open Finset
open scoped Classical
noncomputable section

variable {α Y : Type} [DecidableEq α] [Fintype α] [Fintype Y]
variable {A : Finset (Finset α)} {p r q δ : ℝ} {b w d e : ℕ}

theorem product_bound (m : SpreadLaw A r) (hr : 0 < r)
    (hp : 0 < p) (h1 : p < 1) (width : ∀ t ∈ A, t.card ≤ w)
    (hd : w < 2^d) (hd1 : 0 < d) (he : reserve e ≤ δ)
    (enough : 64 * ((d+e:ℕ):ℝ) ≤ p*r) :
    (∑ W, if hit A bit W then 0 else weight p W) ≤ δ/8 := by
  let n := d+e
  let g := p/n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have g0 : 0 < g := div_pos hp hn'
  have g1 : g < 1 := (div_lt_iff₀ hn').mpr (by linarith)
  have budget : 64 ≤ g*r := by
    rw [show g = p/(n:ℝ) from rfl, div_mul_eq_mul_div, le_div_iff₀ hn']
    exact enough
  have bound : (n:ℝ)*g ≤ p := by
    unfold g
    apply le_of_eq
    field_simp
  have start : missing m ∅ w < reserve w := by
    have h : missing m ∅ w = 0 := by
      apply sum_eq_zero
      intro L hl
      have l : live A ∅ w L :=
        ⟨L, hl, by simp, by simpa using width L hl⟩
      exact if_pos l
    rw [h]
    exact reserve_pos w
  have h := retry m hr g0 g1 budget n d e rfl hd start bound h1.le
  have hpw : potential w ≤ 1/8 := by unfold potential; linarith [reserve_pos w]
  have cost : reserve e * potential w ≤ δ/8 := by
    nlinarith only [he, mul_le_mul_of_nonneg_left hpw (reserve_pos e).le]
  simpa [misses,mul_ite] using h.trans cost

/-- Finite version using integer thresholds, with no supplied product bound. -/
theorem hitting_dyadic (m : SpreadLaw A r) (hr : 0 < r)
    (R : Y → ℝ) (B : α → Y → Bool) (hR : ∀ y, 0 ≤ R y)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ)
    (hw : w ≤ b) (hb : (1/4:ℝ)^b ≤ δ) (hd : w < 2^d) (hd1 : 0 < d)
    (he : reserve e ≤ δ) (enough : 4096*((d+e:ℕ):ℝ) ≤ q*r)
    (width : ∀ t ∈ A, t.card ≤ w) (indB : LocalProduct R B q (2*(b+w))) :
    (∑ y, if hit A B y then 0 else R y) < δ := by
  have pq : 0 < q/64 := by positivity
  have pq' : q/64 < 1 := by linarith
  have good := product_bound m hr pq pq' width hd hd1 he (by linarith only [enough])
  exact hitting_of_product_64 (weight (q/64)) R (weight_nonneg pq.le pq'.le) hR
    bit B q δ hq hq' hδ b w hw hb (weight_law _ _) indB A width good

def logTwo (x : ℝ) := Real.log x / Real.log 2
def cutoff (w : ℕ) (δ : ℝ) := max w ⌈logTwo (1/δ)/2⌉₊
def requiredSpread (w : ℕ) (q δ : ℝ) := (4096/q) * logTwo (4*w/δ)

private theorem param (hw : 1 ≤ w) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d e : ℕ, w < 2^d ∧ 0 < d ∧ reserve e ≤ δ ∧
      (1/4:ℝ)^(cutoff w δ) ≤ δ ∧ ((d+e:ℕ):ℝ) ≤ logTwo (4*w/δ) := by
  let d := ⌊logTwo w⌋₊+1
  let e := ⌈logTwo (1/δ)⌉₊
  have wpos : 0 < (w:ℝ) := by exact_mod_cast hw
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have nn : 0 ≤ logTwo (1/δ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hδ).mpr hδ'.le)) lpos.le
  have hx : logTwo w < (d:ℝ) := by
    simpa [d] using Nat.lt_floor_add_one (logTwo w)
  have hd : (w:ℝ) < 2^d := by
    rw [← Real.log_lt_log_iff wpos (by positivity), Real.log_pow]
    exact (div_lt_iff₀ lpos).mp hx
  have dy (k : ℕ) (hk : logTwo (1/δ) ≤ (k:ℝ)) : (1/2:ℝ)^k ≤ δ := by
    have lt : 1/δ ≤ (2:ℝ)^k := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact (div_le_iff₀ lpos).mp hk
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at lt
    linarith
  refine ⟨d,e,by exact_mod_cast hd, by unfold d; omega, dy e (Nat.le_ceil _), ?_, ?_⟩
  · have hb : logTwo (1/δ)/2 ≤ (cutoff w δ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num, ← pow_mul]
    exact dy _ (by push_cast; linarith)
  · have h1 : (d:ℝ) ≤ logTwo w + 1 := by
      have h := Nat.floor_le (div_nonneg (Real.log_natCast_nonneg w) lpos.le)
      unfold d logTwo
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h2 : (e:ℝ) < logTwo (1/δ) + 1 := Nat.ceil_lt_add_one nn
    have hs : logTwo (4*w/δ) = 2 + logTwo w + logTwo (1/δ) := by
      unfold logTwo
      rw [Real.log_div (by positivity) hδ.ne', Real.log_mul (by norm_num) wpos.ne',
        Real.log_div one_ne_zero hδ.ne', Real.log_one, show (4:ℝ) = 2^2 by norm_num,
        Real.log_pow]
      push_cast
      field_simp
      ring
    rw [hs, Nat.cast_add]
    linarith

/-- Theorem 2 with a smaller sufficient spread parameter. All probability
inputs are finite. The auxiliary product sample is internal to the proof. -/
theorem hitting (m : SpreadLaw A r)
    (R : Y → ℝ) (B : α → Y → Bool) (hR : ∀ y, 0 ≤ R y)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hw : 1 ≤ w) (width : ∀ t ∈ A, t.card ≤ w)
    (spread : requiredSpread w q δ ≤ r)
    (indB : LocalProduct R B q (2 * (w + cutoff w δ))) :
    (∑ y, if hit A B y then 0 else R y) < δ := by
  obtain ⟨d,e,hd,hd1,he,hb,hlog⟩ := param hw hδ hδ'
  have budget : 4096 * ((d+e:ℕ):ℝ) ≤ q*r := by
    unfold requiredSpread at spread
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at spread
    linarith
  have hr : 0 < r := by
    have hn : 0 < ((d+e:ℕ):ℝ) := by positivity
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hq.le h]
  rw [Nat.add_comm w] at indB
  exact hitting_dyadic m hr R B hR hq hq' hδ (le_max_left _ _) hb hd hd1 he budget width indB


def above (A : Finset (Finset α)) (C : Finset α) := A.filter (C ⊆ ·)
def petals (A : Finset (Finset α)) (C : Finset α) :=
  (above A C).image (fun t => t \ C)

omit [Fintype α] in
private theorem petals_card (A : Finset (Finset α)) (C : Finset α) :
    (petals A C).card = (above A C).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  change x \ C = y \ C at he
  exact (sdiff_union_of_subset h1).symm.trans ((congrArg (· ∪ C) he).trans
    (sdiff_union_of_subset h2))

omit [Fintype α] in
private theorem residual_count (A : Finset (Finset α)) (C F : Finset α) :
    (above (petals A C) F).card ≤ (above A (C ∪ F)).card := by
  apply le_trans _ (card_image_le (s := above A (C ∪ F)) (f := fun t => t \ C))
  apply card_le_card
  intro x hx
  obtain ⟨hpet,hf⟩ := mem_filter.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hpet
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,union_subset hc (hf.trans sdiff_subset)⟩,rfl⟩

private theorem core (A : Finset (Finset α)) (hr : 1 < r)
    (width : ∀ t ∈ A, t.card ≤ w) (large : r^w < (A.card:ℝ)) :
    ∃ C : Finset α, 2 ≤ (above A C).card ∧
      (∀ i, i ∈ C ↔ ∀ t ∈ above A C, i ∈ t) ∧ Nonempty (SpreadLaw (petals A C) r) := by
  have r0 : 0 < r := by linarith
  let pool := {C ∈ (univ : Finset (Finset α)) | (A.card:ℝ) ≤ (above A C).card * r^C.card}
  have ex : pool.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [pool,above]
  obtain ⟨C,hC,hmax⟩ := exists_max_image pool card ex
  have qualifies : (A.card:ℝ) ≤ (above A C).card * r^C.card := (mem_filter.mp hC).2
  have count : 0 < (above A C).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at qualifies
    exact (not_lt_of_ge qualifies) ((pow_pos r0 w).trans large)
  have chw : C.card ≤ w := by
    obtain ⟨t,ht⟩ := card_pos.mp count
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    exact (card_le_card hc).trans (width t ht)
  have two : 2 ≤ (above A C).card := by
    by_contra! h
    have one : (above A C).card = 1 := by omega
    rw [one,Nat.cast_one,one_mul] at qualifies
    exact (not_lt_of_ge (qualifies.trans (pow_le_pow_right₀ hr.le chw))) large
  have through (F : Finset α) :
      ((above (petals A C) F).card:ℝ) * r^F.card ≤ (above A C).card := by
    by_cases empty : F = ∅
    · rw [empty,card_empty,pow_zero,mul_one]
      exact_mod_cast (card_le_card (filter_subset _ _)).trans (petals_card A C).le
    by_cases zero : (above (petals A C) F).card = 0
    · simp [zero]
    have dis : Disjoint C F := by
      obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      obtain ⟨ht,hf⟩ := mem_filter.mp hu
      obtain ⟨t,_,rfl⟩ := mem_image.mp ht
      exact disjoint_left.mpr fun i hi hif => (mem_sdiff.mp (hf hif)).2 hi
    have n : C ∪ F ∉ pool := by
      intro h
      have fail := hmax _ h
      have hf := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      rw [card_union_of_disjoint dis] at fail
      omega
    have huge : ((above A (C ∪ F)).card:ℝ)*r^(C ∪ F).card < A.card := by
      exact lt_of_not_ge fun h => n (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [card_union_of_disjoint dis,pow_add] at huge
    apply le_of_mul_le_mul_right _ (pow_pos r0 C.card)
    calc
      _ ≤ ((above A (C ∪ F)).card:ℝ) * r^F.card * r^C.card := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (residual_count A C F))
            (pow_pos r0 _).le) (pow_pos r0 _).le
      _ = ((above A (C ∪ F)).card:ℝ)*(r^C.card*r^F.card) := by ring
      _ ≤ _ := huge.le.trans qualifies
  have pos : 0 < ((above A C).card:ℝ) := by exact_mod_cast count
  refine ⟨C,two,?_,?_⟩
  · intro i
    constructor
    · exact fun hi t ht => (mem_filter.mp ht).2 hi
    intro hall
    by_contra h
    have all : above (petals A C) {i} = petals A C := by
      apply filter_true_of_mem
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hall t ht,h⟩)
    have cut := through {i}
    rw [all,petals_card,card_singleton,pow_one] at cut
    nlinarith
  · refine ⟨⟨fun _ => 1 / ((above A C).card:ℝ), fun _ _ => by positivity, ?_, ?_⟩⟩
    · rw [sum_const, nsmul_eq_mul, petals_card]
      field_simp
    · intro F
      rw [← sum_filter, sum_const, nsmul_eq_mul, div_pow, one_pow]
      change ((above (petals A C) F).card:ℝ) * (1 / ((above A C).card:ℝ)) ≤ _
      field_simp
      exact through F

def forced (C : Finset α) (B : α → Y → Bool) (i : α) (y : Y) : Bool :=
  if i ∈ C then true else B i y

omit [Fintype α] [Fintype Y] in
private theorem force_hit (A : Finset (Finset α)) (C : Finset α)
    (B : α → Y → Bool) (y : Y) :
    hit (above A C) (forced C B) y ↔ hit (petals A C) B y := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨t \ C,mem_image.mpr ⟨t,ht,rfl⟩,?_⟩
    intro i hi
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
    simpa [forced,hout] using h i hin
  · rintro ⟨u,hu,h⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    refine ⟨t,ht,?_⟩
    intro i hi
    by_cases hc : i ∈ C
    · simp [forced,hc]
    · simpa [forced,hc] using h i (mem_sdiff.mpr ⟨hi,hc⟩)

/-- Robust sunflower for arbitrary distinct terms of width at most w.
Forcing the actual intersection uses the original law, without conditioning. -/
theorem sunflower (R : Y → ℝ) (B : α → Y → Bool) (hR : ∀ y, 0 ≤ R y)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hw : 1 ≤ w) (width : ∀ t ∈ A, t.card ≤ w)
    (large : requiredSpread w q δ ^ w < (A.card:ℝ))
    (indB : LocalProduct R B q (2 * (w + cutoff w δ))) :
    ∃ D ⊆ A, ∃ C : Finset α, 2 ≤ D.card ∧
      (∀ i, i ∈ C ↔ ∀ t ∈ D, i ∈ t) ∧
      (∑ y, if hit D (forced C B) y then 0 else R y) < δ := by
  have big : 1 < requiredSpread w q δ := by
    obtain ⟨d,e,_,hd,_,_,hl⟩ := param hw hδ hδ'
    have h1 : (1:ℝ) ≤ ((d+e:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ d+e by omega)
    rw [requiredSpread,div_mul_eq_mul_div,lt_div_iff₀ hq]
    linarith
  obtain ⟨C,two,hc,⟨m⟩⟩ := core A big width large
  have hwidth : ∀ t ∈ petals A C, t.card ≤ w := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact (card_le_card sdiff_subset).trans (width u (mem_filter.mp hu).1)
  refine ⟨above A C, filter_subset _ _, C, two,hc,?_⟩
  simp_rw [force_hit]
  exact hitting m R B hR hq hq' hδ hδ' hw hwidth le_rfl indB

#print axioms hitting
#print axioms sunflower

end
end SharpSpan
