import Sunflowers
import Pruning
/-!
One core-selection argument for both a gate and the output. The objective
is the mass of a core times r to its size. Maximizing it gives a spread
law on residual certificates without any tie-breaking assumptions.
-/
namespace SharpSpan
namespace Separation
open Finset
noncomputable section
open scoped Classical

variable {α Ω V : Type} [DecidableEq α]

def mass (p : Ω → ℝ) (s : Finset Ω) := ∑ x ∈ s, p x

theorem mass_mono {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {s t : Finset Ω}
    (h : s ⊆ t) : mass p s ≤ mass p t :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hp i)

theorem mass_nonneg {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Finset Ω) :
    0 ≤ mass p s := sum_nonneg fun i _ => hp i

theorem mass_union {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (s t : Finset Ω) :
    mass p (s ∪ t) ≤ mass p s + mass p t := by
  have he : mass p (s ∪ t) + mass p (s ∩ t) = mass p s + mass p t :=
    sum_union_inter
  linarith only [he, mass_nonneg hp (s ∩ t)]

theorem mass_cover {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    {I : Type} (s : Finset I) (A : I → Finset Ω) :
    mass p (s.biUnion A) ≤ ∑ i ∈ s, mass p (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (mass_union hp _ _).trans (add_le_add le_rfl ih)

def contain (E : Finset Ω) (Z : Ω → Finset α) (S : Finset α) :=
  E.filter fun x => S ⊆ Z x

def SpreadThrough [Fintype Ω] (p : Ω → ℝ) (X : Ω → Finset α) (R : ℝ) (w : ℕ) :=
  ∀ S : Finset α, S.card ≤ w → mass p (contain univ X S) ≤ (1/R)^S.card

/-- Turn the distribution on labels into one on certificates, preserving
multiplicity when many labels have the same certificate. -/
theorem pushSpread {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (E : Finset Ω) (Z : Ω → Finset α) {r : ℝ} (r0 : 0 < r)
    (positive : 0 < mass p E)
    (through : ∀ F, mass p (contain E Z F) * r^F.card ≤ mass p E) :
    Nonempty (SpreadLaw (E.image Z) r) := by
  let f := fun T => ∑ x ∈ E with Z x = T, p x
  have eq (g : Finset α → ℝ) :
      ∑ T ∈ E.image Z, f T * g T = ∑ x ∈ E, p x * g (Z x) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to
      (show ∀ x ∈ E, Z x ∈ E.image Z from fun _ hx => mem_image_of_mem Z hx)
      (fun x => p x * g (Z x)))
    apply sum_congr rfl
    intro T _
    simp only [f, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  refine ⟨⟨fun T => f T / mass p E, ?_, ?_, ?_⟩⟩
  · intro T _
    exact div_nonneg (sum_nonneg fun i _ => hp i) positive.le
  · have total : (∑ T ∈ E.image Z, f T) = mass p E := by
      simpa only [mul_one,mass] using eq (fun _ => 1)
    simp only [div_eq_mul_inv, ← sum_mul, total, mul_inv_cancel₀ positive.ne']
  · intro F
    have e : (∑ T ∈ E.image Z, if F ⊆ T then f T else 0) = mass p (contain E Z F) := by
      simpa only [mul_ite,mul_one,mul_zero,contain,mass,sum_filter] using
        eq (fun T => if F ⊆ T then 1 else 0)
    calc
      _ = mass p (contain E Z F) / mass p E := by
        rw [← e]
        simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
      _ ≤ _ := by
        rw [div_pow, one_pow, div_le_div_iff₀ positive (pow_pos r0 _), one_mul]
        exact through F

variable [Fintype α] [Fintype Ω]
variable {p : Ω → ℝ} {X : Ω → Finset α} {r : ℝ} {w t : ℕ}

/-- A heavy set of positive examples yields a short core and spread petals.
At the output we use t = 0, forcing the core to be empty. -/
theorem shortCore (hp : ∀ x, 0 ≤ p x) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w)
    (E : Finset Ω) (Z : Ω → Finset α) (sub : ∀ x ∈ E, Z x ⊆ X x)
    (width : ∀ x ∈ E, (Z x).card ≤ w)
    (heavy : (1/16:ℝ)^(t+1) < mass p E) :
    ∃ C : Finset α, C.card ≤ t ∧ mass p E ≤ (1/16:ℝ)^C.card ∧ (contain E Z C).Nonempty ∧
      Nonempty (SpreadLaw ((contain E Z C).image fun x => Z x \ C) r) := by
  let score (C : Finset α) := mass p (contain E Z C) * r^C.card
  obtain ⟨C,_,maxC⟩ := exists_max_image univ score univ_nonempty
  have dominates : mass p E ≤ score C := by
    simpa [score,contain] using maxC ∅ (mem_univ _)
  have pos : 0 < mass p (contain E Z C) := by
    have posScore := lt_of_lt_of_le ((by positivity : 0 < (1/16:ℝ)^(t+1)).trans heavy) dominates
    exact pos_of_mul_pos_left posScore (pow_pos r0 C.card).le
  have ne : (contain E Z C).Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn,mass] at pos
  obtain ⟨x,hx⟩ := id ne
  obtain ⟨he,hc⟩ := mem_filter.mp hx
  have cw := (card_le_card hc).trans (width x he)
  have cost : mass p E ≤ (1/16:ℝ)^C.card := by
    have sc : mass p (contain E Z C) ≤ (1/(16*r))^C.card := by
      apply le_trans _ (spread C cw)
      apply mass_mono hp
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, Subset.trans h2 (sub x h1)⟩
    calc
      _ ≤ score C := dominates
      _ ≤ (1/(16*r))^C.card * r^C.card :=
        mul_le_mul_of_nonneg_right sc (pow_pos r0 _).le
      _ = (1/16:ℝ)^C.card := by rw [← mul_pow]; congr 1; field_simp
  have small : C.card ≤ t := by
    by_contra! h
    exact heavy.not_ge (cost.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))
  refine ⟨C,small,cost,ne,pushSpread hp _ _ r0 pos ?_⟩
  intro F
  let D := contain (contain E Z C) (fun x => Z x \ C) F
  by_cases hn : D.Nonempty
  · have dis : Disjoint C F := by
      obtain ⟨y,hy⟩ := hn
      exact disjoint_left.mpr fun i hi hf =>
        (mem_sdiff.mp ((mem_filter.mp hy).2 hf)).2 hi
    have le : D ⊆ contain E Z (C ∪ F) := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨h3,union_subset h4 (Subset.trans h2 sdiff_subset)⟩
    apply le_of_mul_le_mul_right _ (pow_pos r0 C.card)
    calc
      _ = mass p D * r^(C ∪ F).card := by
        rw [card_union_of_disjoint dis,pow_add]
        dsimp [D]; ring
      _ ≤ score (C ∪ F) :=
        mul_le_mul_of_nonneg_right (mass_mono hp le) (pow_pos r0 _).le
      _ ≤ _ := maxC _ (mem_univ _)
  · change mass p D * _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,show mass p ∅ = 0 by simp [mass],zero_mul]
    exact pos.le


/-- A real-valued monotone function with a short certificate at each input.
The equivalent list of offers uses the score f T for every short set T. -/
def Short (t : ℕ) (f : Finset α → ℝ) :=
  Monotone f ∧ ∀ x, ∃ T ⊆ x, T.card ≤ t ∧ f T = f x

variable [Fintype V] {q : V → ℝ} {Y : V → Finset α} {δ : ℝ}

def Hits (q : V → ℝ) (Y : V → Finset α) (w : ℕ) (r δ : ℝ) :=
  ∀ A : Finset (Finset α), (∀ T ∈ A, T.card ≤ w) → SpreadLaw A r →
    mass q (univ.filter fun v => ¬ ∃ T ∈ A, T ⊆ Y v) ≤ δ

/-- Above the error budget there is a small trigger and an attainable score
whose false positives are contained in an unconditional miss. -/
theorem trigger (hp : ∀ x, 0 ≤ p x) (hq : ∀ v, 0 ≤ q v) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w) (hits : Hits q Y w r δ)
    {f : Finset α → ℝ} (hf : Short w f)
    (E : Finset Ω) (heavy : (1/16:ℝ)^(t+1) < mass p E) :
    ∃ C : Finset α, C.card ≤ t ∧ mass p E ≤ (1/16:ℝ)^C.card ∧ ∃ x ∈ E, C ⊆ X x ∧
      mass q (univ.filter fun v => C ⊆ Y v ∧ f (Y v) < f (X x)) ≤ δ := by
  choose Z sub width val using (fun x => hf.2 (X x))
  obtain ⟨C,cw,cost,ne,⟨law⟩⟩ := shortCore hp r0 spread E Z (fun x _ => sub x)
    (fun x _ => width x) heavy
  obtain ⟨x,hx,mn⟩ := exists_min_image (contain E Z C) (fun x => f (X x)) ne
  obtain ⟨ex,cx⟩ := mem_filter.mp hx
  refine ⟨C,cw,cost,x,ex,Subset.trans cx (sub x),?_⟩
  have wid : ∀ T ∈ ((contain E Z C).image fun x => Z x \ C), T.card ≤ w := by
    intro T ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    exact (card_le_card sdiff_subset).trans (width y)
  apply le_trans _ (hits _ wid law)
  apply mass_mono hq
  intro v hv
  obtain ⟨hu,cv,lt⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hu,?_⟩
  rintro ⟨T,ht,tv⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have suby : Z y ⊆ Y v := by
    intro i hi
    by_cases c : i ∈ C
    · exact cv c
    · exact tv (mem_sdiff.mpr ⟨hi,c⟩)
  exact (not_lt_of_ge ((mn y hy).trans ((val y) ▸ hf.1 suby : f (X y) ≤ f (Y v)))) lt

theorem output (hp : ∀ x, 0 ≤ p x) (hq : ∀ v, 0 ≤ q v) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w) (hits : Hits q Y w r δ)
    {f : Finset α → ℝ} (hf : Short w f)
    (heavy : 1/16 < mass p (univ.filter fun x => 1 ≤ f (X x))) :
    mass q (univ.filter fun v => f (Y v) < 1) ≤ δ := by
  obtain ⟨C,hC,_,x,hx,_,hb⟩ := trigger (t := 0) hp hq r0 spread hits hf
    (univ.filter fun x => 1 ≤ f (X x)) (by simpa using heavy)
  have he : C = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hC)
  apply le_trans _ hb
  apply mass_mono hq
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, he ▸ empty_subset _,
    lt_of_lt_of_le (mem_filter.mp hv).2 (mem_filter.mp hx).2⟩

def Safe (q : V → ℝ) (Y : V → Finset α) (δ : ℝ) (f : Finset α → ℝ)
    (C : Finset α) (z : ℝ) :=
  mass q (univ.filter fun v => C ⊆ Y v ∧ f (Y v) < z) ≤ δ

/-- For each input use the largest safe score offered on any short subset. -/
theorem compress (hp : ∀ x, 0 ≤ p x) (hq : ∀ v, 0 ≤ q v) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w) (hits : Hits q Y w r δ) (d0 : 0 ≤ δ)
    {f : Finset α → ℝ} (hf : Short w f) (t : ℕ) :
    ∃ g : Finset α → ℝ, Short t g ∧
      (∀ C, Safe q Y δ f C (g C)) ∧
      mass p (univ.filter fun x => g (X x) < f (X x)) ≤ (1/16:ℝ)^(t+1) := by
  let scores (x : Finset α) := (univ.image f).filter fun z =>
    ∃ C ⊆ x, C.card ≤ t ∧ Safe q Y δ f C z
  have ne (x) : (scores x).Nonempty := by
    refine ⟨f ∅,mem_filter.mpr ⟨mem_image_of_mem f (mem_univ _),
      ∅,empty_subset _, by simp, ?_⟩⟩
    have low (v : V) : ¬ f (Y v) < f ∅ := not_lt_of_ge (hf.1 (empty_subset _))
    simpa [Safe, low, mass] using d0
  let g x := (scores x).max' (ne x)
  have achieves (x) : ∃ C ⊆ x, C.card ≤ t ∧ Safe q Y δ f C (g x) :=
    (mem_filter.mp (max'_mem (scores x) (ne x))).2
  have att (x) : g x ∈ univ.image f :=
    (mem_filter.mp (max'_mem (scores x) (ne x))).1
  have takes {x C z} (sub : C ⊆ x) (size : C.card ≤ t)
      (safe : Safe q Y δ f C z) (avail : z ∈ univ.image f) : z ≤ g x :=
    le_max' _ _ (mem_filter.mpr ⟨avail,C,sub,size,safe⟩)
  have mon : Monotone g := by
    intro x y le
    obtain ⟨C,sub,size,safe⟩ := achieves x
    exact takes (Subset.trans sub le) size safe (att x)
  refine ⟨g,⟨mon,?_⟩,?_,?_⟩
  · intro x
    obtain ⟨C,sub,size,safe⟩ := achieves x
    exact ⟨C,sub,size,le_antisymm (mon sub) (takes Subset.rfl size safe (att x))⟩
  · intro x
    obtain ⟨C,sub,_,safe⟩ := achieves x
    apply le_trans _ safe
    apply mass_mono hq
    intro v hv
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨h,Subset.trans sub h1,h2⟩
  · by_contra! h
    obtain ⟨C,size,_,x,hx,sub,safe⟩ := trigger hp hq r0 spread hits hf _ h
    exact (not_lt_of_ge (takes sub size safe (mem_image_of_mem f (mem_univ _))))
      (mem_filter.mp hx).2

end
end Separation
end SharpSpan
