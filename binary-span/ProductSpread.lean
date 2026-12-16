import SharpSpan
import Mathlib.Data.Finset.Max

/-!
Product hitting via a decreasing width budget and retries.
All sets, labels, and samples live on one finite ground set.
-/
namespace SharpSpan
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

noncomputable section

def bit (i : α) (W : Finset α) : Bool := decide (i ∈ W)

def weight (p : ℝ) (W : Finset α) : ℝ :=
  ∏ i : α, if i ∈ W then p else 1-p

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) (W : Finset α) :
    0 ≤ weight p W :=
  prod_nonneg fun _ _ => by split; exact hp; exact sub_nonneg.mpr h

private theorem factor (p : ℝ) (u : α → Bool → ℝ) :
    (∑ W, weight p W * ∏ i, u i (bit i W)) =
    ∏ i, ((1-p) * u i false + p * u i true) := by
  simp_rw [add_comm ((1-p) * _)]
  rw [prod_add (fun i => p * u i true) (fun i => (1-p)*u i false), powerset_univ]
  apply sum_congr rfl
  intro W _
  unfold weight
  rw [← prod_mul_distrib, ← prod_sdiff (subset_univ W)]
  rw [mul_comm]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [bit, hi]
  · apply prod_congr rfl
    intro i hi
    simp [bit, (mem_sdiff.1 hi).2]

theorem weight_law (p : ℝ) (k : ℕ) :
    LocalProduct (weight (α := α) p) bit p k := by
  intro s _ u
  let f := fun i b => if i ∈ s then u i b else (1:ℝ)
  have extend (W : Finset α) : (∏ i ∈ s, u i (bit i W)) = ∏ i, f i (bit i W) := by
    rw [← prod_subset (subset_univ s) (fun i _ h => by simp [f, h])]
    exact prod_congr rfl fun i hi => by simp [f,hi]
  simp_rw [extend]
  rw [factor, ← prod_subset (subset_univ s) (fun i _ h => by simp [f,h])]
  exact prod_congr rfl fun i hi => by simp [f,hi]

theorem weight_sum (p : ℝ) : ∑ W : Finset α, weight p W = 1 := by
  simpa using factor p (fun (_ : α) _ => 1)

private theorem factor_union (p q : ℝ) (u : α → Bool → ℝ) :
    (∑ W, weight p W * ∑ Z, weight q Z * ∏ i, u i (bit i (W ∪ Z))) =
    ∑ S, weight (p + (1-p)*q) S * ∏ i, u i (bit i S) := by
  let f := fun i b => (1-q)*u i b + q*u i true
  have within (W : Finset α) :
      (∑ Z, weight q Z * ∏ i, u i (bit i (W ∪ Z))) = ∏ i, f i (bit i W) := by
    have hu (Z : Finset α) (i : α) : bit i (W ∪ Z) = (bit i W || bit i Z) := by
      by_cases h : i ∈ W <;> simp [bit,h]
    simp_rw [hu]
    simpa [f] using factor q (fun i b => u i (bit i W || b))
  simp_rw [within]
  rw [factor, factor]
  apply prod_congr rfl
  intro i _
  unfold f
  ring

private theorem exact_atom (S T : Finset α) :
    (∏ i, if bit i S = bit i T then (1:ℝ) else 0) = if S = T then 1 else 0 := by
  by_cases h : S = T
  · simp [h]
  rw [if_neg h]
  have h' : ∃ i, bit i S ≠ bit i T := by
    by_contra! h'
    exact h (Finset.ext fun i => by simpa [bit] using h' i)
  obtain ⟨i,hi⟩ := h'
  exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Expose one Bernoulli round and absorb its overlap with the residual sample. -/
theorem union_law (p q : ℝ) (g : Finset α → ℝ) :
    (∑ S, weight (p + (1-p)*q) S * g S) =
    ∑ W, weight p W * ∑ Z, weight q Z * g (W ∪ Z) := by
  have atom (T : Finset α) :
      weight (p + (1-p)*q) T =
      ∑ W, weight p W * ∑ Z, weight q Z * (if W ∪ Z = T then 1 else 0) := by
    have he := factor_union p q (fun i b => if b = bit i T then 1 else 0)
    simp_rw [exact_atom] at he
    simpa [mul_ite] using he.symm
  simp_rw [atom, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro W _
  rw [← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [mul_ite, ite_mul]

/-- Adding a prescribed set to a sample costs at most p raised to minus its size. -/
theorem weight_erase {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) (V F : Finset α) :
    weight p (V \ F) * p^F.card ≤ weight p V := by
  have he : p^F.card = ∏ i : α, if i ∈ F then p else 1 := by
    rw [← prod_subset (subset_univ F) (fun i _ hi => if_neg hi)]
    simp
  rw [he]
  unfold weight
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply mul_nonneg
    · split; exact hp; exact sub_nonneg.mpr h
    · split; exact hp; exact zero_le_one
  intro i _
  by_cases hi : i ∈ F
  · by_cases hv : i ∈ V
    · simp [hi,hv]
      nlinarith
    · simpa [hi,hv] using mul_le_of_le_one_right (sub_nonneg.mpr h) h
  · simp [hi]


open scoped Classical

/-- Labels are the original terms. They always carry their original masses. -/
structure SpreadLaw (A : Finset (Finset α)) (r : ℝ) where
  mass : Finset α → ℝ
  pos : ∀ L ∈ A, 0 ≤ mass L
  total : ∑ L ∈ A, mass L = 1
  spread : ∀ F : Finset α, (∑ L ∈ A, if F ⊆ L then mass L else 0) ≤ (1/r)^F.card

/-- The state consists only of the bits already sampled, C, and the width cap s. -/
def live (A : Finset (Finset α)) (C : Finset α) (s : ℕ) (L : Finset α) : Prop :=
  ∃ T ∈ A, T \ C ⊆ L ∧ (T \ C).card ≤ s

variable {A : Finset (Finset α)} {s : ℕ} {C W L : Finset α}

omit [Fintype α] in
theorem live_more (h : live A C s L) (W : Finset α) : live A (C ∪ W) s L := by
  obtain ⟨T,ht,hl,hs⟩ := h
  have sub : T \ (C ∪ W) ⊆ T \ C := by
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  exact ⟨T,ht,sub.trans hl,(card_le_card sub).trans hs⟩

/-- Decode V without knowing W or the label. -/
def shortIn (A : Finset (Finset α)) (C : Finset α) (s : ℕ) (V : Finset α) :=
  ∃ T ∈ A, (T \ C).card ≤ s ∧ T \ C ⊆ V

omit [Fintype α] in
def decode (A : Finset (Finset α)) (C : Finset α) (s : ℕ) (V : Finset α) :=
  if h : shortIn A C s V then h.choose \ C else ∅

omit [Fintype α] in
theorem decode_card (A : Finset (Finset α)) (C : Finset α) (s : ℕ) (V : Finset α) :
    (decode A C s V).card ≤ s := by
  unfold decode
  split
  next h => exact h.choose_spec.2.1
  next => simp

omit [Fintype α] in
theorem encode (old : live A C s L) (lost : ¬live A (C ∪ W) (s/2) L) :
    ∃ V F : Finset α, F ⊆ decode A C s V ∧ s/2 < F.card ∧ V \ F = W ∧ F ⊆ L := by
  let choices := {F ∈ L.powerset | shortIn A C s (W ∪ F)}
  have ex : choices.Nonempty := by
    obtain ⟨T,ht,hl,hs⟩ := old
    exact ⟨L, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), T, ht, hs,
      hl.trans subset_union_right⟩⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image choices card ex
  have sub := mem_powerset.mp (mem_filter.mp hF).1
  have h := (mem_filter.mp hF).2
  let T := h.choose
  obtain ⟨ht,hs,hsub⟩ := h.choose_spec
  let D := T \ (C ∪ W)
  have df : D ⊆ F := by
    intro i hi
    obtain ⟨hit,hout⟩ := mem_sdiff.mp hi
    rw [mem_union] at hout
    exact (mem_union.mp (hsub (mem_sdiff.mpr ⟨hit,fun hc => hout (.inl hc)⟩))).resolve_left
      (fun hw => hout (.inr hw))
  have hd : D ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (df.trans sub), T,ht,hs,?_⟩
    intro i hi
    obtain ⟨hit,hc⟩ := mem_sdiff.mp hi
    by_cases hw : i ∈ W
    · exact mem_union.mpr (.inl hw)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hit,fun hu => (mem_union.mp hu).elim hc hw⟩))
  have eq : D = F := eq_of_subset_of_card_le df (hmin D hd)
  refine ⟨W ∪ F,F,?_,?_,?_,sub⟩
  · rw [decode, dif_pos h]
    intro i hi
    rw [← eq] at hi
    obtain ⟨hit,hout⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hit,fun hc => hout (mem_union.mpr (.inl hc))⟩
  · exact lt_of_not_ge fun small => lost ⟨T,ht,df.trans sub,by change D.card ≤ _; rwa [eq]⟩
  · ext i
    have avoid : i ∈ F → i ∉ W := by
      intro hi
      rw [← eq] at hi
      exact fun hw => (mem_sdiff.mp hi).2 (mem_union.mpr (.inr hw))
    simp only [mem_sdiff,mem_union]
    tauto


variable {r γ : ℝ}

/-- The missing mass and the mass lost when reducing the cap after W. -/
def missing (m : SpreadLaw A r) (C : Finset α) (s : ℕ) :=
  ∑ L ∈ A, if live A C s L then 0 else m.mass L

def loss (m : SpreadLaw A r) (C W : Finset α) (s : ℕ) :=
  ∑ L ∈ A, if live A C s L ∧ ¬live A (C ∪ W) (s/2) L then m.mass L else 0

omit [Fintype α] in
theorem loss_pos (m : SpreadLaw A r) (C W : Finset α) (s : ℕ) : 0 ≤ loss m C W s := by
  apply sum_nonneg
  intro i hi
  split
  · exact m.pos i hi
  · exact le_rfl

/-- Each dropped label pays for at least one pair (V,F). -/
private theorem decode_bound (m : SpreadLaw A r) (C W : Finset α) (s : ℕ) :
    loss m C W s ≤ ∑ V, ∑ F ∈ (decode A C s V).powerset,
      if s/2 < F.card ∧ V \ F = W then (1/r)^F.card else 0 := by
  let bill := fun (L V F : Finset α) =>
    if s/2 < F.card ∧ V \ F = W then (if F ⊆ L then m.mass L else 0) else 0
  have pos (i : Finset α) (hi : i ∈ A) (V F : Finset α) : 0 ≤ bill i V F := by
    unfold bill
    split
    · split; exact m.pos i hi; exact le_rfl
    · exact le_rfl
  calc
    _ ≤ ∑ L ∈ A, ∑ V, ∑ F ∈ (decode A C s V).powerset, bill L V F := by
      apply sum_le_sum
      intro i hi
      split
      next h =>
        obtain ⟨V,F,hf,hsize,he,sub⟩ := encode h.1 h.2
        have h1 := single_le_sum (s := (decode A C s V).powerset)
          (f := bill i V) (fun f _ => pos i hi V f) (mem_powerset.mpr hf)
        rw [show bill i V F = m.mass i by simp [bill,hsize,he,sub]] at h1
        exact h1.trans (single_le_sum (f := fun v => ∑ f ∈ (decode A C s v).powerset,
          bill i v f) (fun v _ => sum_nonneg fun f _ => pos i hi v f) (mem_univ V))
      next => exact sum_nonneg fun v _ => sum_nonneg fun f _ => pos i hi v f
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro V _
      rw [sum_comm]
      apply sum_le_sum
      intro F _
      by_cases he : s/2 < F.card ∧ V \ F = W
      · simpa only [bill,if_pos he] using m.spread F
      · simp [bill,he]

private theorem fragment_price (hγ : 0 < γ) (g1 : γ ≤ 1) (hr : 0 < r)
    (budget : 64 ≤ γ*r) (V F : Finset α) (big : s/2 < F.card) :
    weight γ (V \ F) * (1/r)^F.card ≤ weight γ V * (1/8:ℝ)^(s+1) := by
  have step : 1/r ≤ γ * ((1/8:ℝ)^2) := by
    rw [div_le_iff₀ hr]
    linarith
  have power := pow_le_pow_left₀ (by positivity) step F.card
  rw [mul_pow, ← pow_mul] at power
  have decay : (1/8:ℝ)^(2*F.card) ≤ (1/8:ℝ)^(s+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ weight γ (V \ F) * (γ^F.card * (1/8:ℝ)^(s+1)) :=
      mul_le_mul_of_nonneg_left
        (power.trans (mul_le_mul_of_nonneg_left decay (by positivity)))
        (weight_nonneg hγ.le g1 _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weight_erase hγ.le g1 V F) (by positivity)

theorem expected_loss (m : SpreadLaw A r) (C : Finset α) (s : ℕ)
    (hγ : 0 < γ) (g1 : γ ≤ 1) (hr : 0 < r) (budget : 64 ≤ γ*r) :
    (∑ W, weight γ W * loss m C W s) ≤ ((1/4:ℝ)^s / 8) := by
  calc
    _ ≤ ∑ W : Finset α, ∑ V, ∑ F ∈ (decode A C s V).powerset,
        weight γ W * (if s/2 < F.card ∧ V \ F = W then (1/r)^F.card else 0) := by
      apply sum_le_sum
      intro W _
      simpa only [mul_sum] using mul_le_mul_of_nonneg_left (decode_bound m C W s)
        (weight_nonneg hγ.le g1 W)
    _ ≤ ∑ V : Finset α, weight γ V * ((1/4:ℝ)^s / 8) := by
      rw [sum_comm]
      apply sum_le_sum
      intro V _
      rw [sum_comm]
      calc
        _ ≤ ∑ _F ∈ (decode A C s V).powerset, weight γ V * (1/8:ℝ)^(s+1) := by
          apply sum_le_sum
          intro F _
          by_cases h : s/2 < F.card
          · simpa [h, mul_ite] using fragment_price hγ g1 hr budget V F h
          · simp only [h, false_and, if_false, mul_zero, sum_const_zero]
            exact mul_nonneg (weight_nonneg hγ.le g1 V) (by positivity)
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
          calc
            _ ≤ (2:ℝ)^s * (weight γ V * (1/8:ℝ)^(s+1)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (decode_card A C s V))
                (mul_nonneg (weight_nonneg hγ.le g1 _) (by positivity))
            _ = _ := by
              rw [mul_left_comm, pow_succ, ← mul_assoc ((2:ℝ)^s), ← mul_pow]
              rw [show (2:ℝ)*(1/8) = 1/4 by norm_num]
              ring
    _ = _ := by rw [← sum_mul, weight_sum, one_mul]

end
end SharpSpan
