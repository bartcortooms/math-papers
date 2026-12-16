import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
Finite algebra in the span drafts, with explicit inputs.
All index types are finite. No independence or norm estimates are axioms.
The distribution-specific hypotheses are arguments to each theorem.
-/
namespace SharpSpan
open Finset
variable {X I H : Type} [Fintype X] [Fintype I] [Fintype H]

def pair (p f g : X → ℝ) : ℝ := ∑ x, p x * (f x * g x)

def expand (z : I → X → ℝ) (a : I → ℝ) (x : X) : ℝ :=
  ∑ i, a i * z i x

theorem pair_expand (p f : X → ℝ) (z : I → X → ℝ) (a : I → ℝ) :
    pair p f (expand z a) = ∑ i, a i * pair p f (z i) := by
  simp only [pair, expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

variable [DecidableEq I]

/-- Exact orthogonal second moment, allowing unequal variances and a constant. -/
theorem moment (p : X → ℝ) (z : I → X → ℝ) (v a : I → ℝ)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v i else 0) :
    pair p (expand z a) (expand z a) = ∑ i, v i * (a i)^2 := by
  rw [pair_expand]
  apply sum_congr rfl
  intro i _
  have hs : pair p (expand z a) (z i) = pair p (z i) (expand z a) := by
    unfold pair
    apply sum_congr rfl
    intro x _
    rw [mul_comm (expand z a x)]
  rw [hs, pair_expand]
  simp [gram]
  ring

/-- On misses expand the residual 1-F, which is exactly one there. -/
theorem on_misses (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : I → X → ℝ) (v a : I → ℝ)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v i else 0)
    (miss : X → Prop) [DecidablePred miss]
    (vanish : ∀ x, miss x → expand z a x = 1) :
    (∑ x, if miss x then p x else 0) ≤ ∑ i, v i * (a i)^2 := by
  rw [← moment p z v a gram]
  apply sum_le_sum
  intro x _
  by_cases hx : miss x
  · simp [hx, vanish x hx]
  · simp only [if_neg hx]
    exact mul_nonneg (hp x) (mul_self_nonneg _)

/-- Bessel's inequality in a homogeneous level, without dividing by the variance. -/
theorem bessel (p g : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : I → X → ℝ) (v : ℝ) (hv : 0 < v)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v else 0) :
    (∑ i, pair p g (z i) ^ 2) ≤ v * pair p g g := by
  let a := fun i => pair p g (z i)
  let f := expand z a
  have he : pair p f f = v * (∑ i, a i ^ 2) := by
    rw [mul_sum]
    exact moment p z (fun _ => v) a gram
  have hd : pair p g f = ∑ i, a i ^ 2 := by
    simp only [f, pair_expand, a, sq]
  have hc : 0 ≤ v^2 * pair p g g - 2*v * pair p g f + pair p f f := by
    unfold pair
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    convert mul_nonneg (hp x) (sq_nonneg (v * g x - f x)) using 1
    ring
  rw [hd, he] at hc
  change (∑ i, a i ^ 2) ≤ _
  apply le_of_mul_le_mul_left _ hv
  linarith only [hc]

/-- At each high level, rows of c are the binomial-inversion coefficients.
For the paper take L = 2^(j+2w), A = 2^w and v = (p/(1-p))^j.
The Gram relation is required for the entire monomial, even when g forces
some of its bits to one. -/
theorem high_level (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : I → X → ℝ) (v : ℝ) (hv : 0 < v)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v else 0)
    (g : H → X → ℝ) (c : I → H → ℝ) (L A : ℝ) (hL : 0 ≤ L)
    (row : ∀ i, ∑ h, c i h ^ 2 ≤ L)
    (mass : ∑ h, pair p (g h) (g h) ≤ A) :
    (∑ i, (∑ h, c i h * pair p (g h) (z i)) ^ 2) ≤ L * (v * A) := by
  calc
    _ ≤ ∑ i, L * ∑ h, pair p (g h) (z i) ^ 2 := by
      apply sum_le_sum
      intro i _
      exact (sum_mul_sq_le_sq_mul_sq univ (c i) (fun h => pair p (g h) (z i))).trans
        (mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ L * (v * A) := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ hL
      calc
        _ ≤ ∑ h, v * pair p (g h) (g h) :=
          sum_le_sum fun h _ => bessel p (g h) hp z v hv gram
        _ ≤ v * A := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left mass hv.le

section Subsets
variable {α : Type} [DecidableEq α]

/-- Boolean lattice inversion, with no divisibility or characteristic assumptions
needed here. Applying it to the size threshold gives the high-level expansion. -/
def mobius (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ t ∈ s.powerset, (-1:ℝ)^(s.card-t.card) * f t

theorem mobius_insert (f : Finset α → ℝ) (s : Finset α) (i : α) (hi : i ∉ s) :
    mobius f (insert i s) = mobius (fun t => f (insert i t) - f t) s := by
  unfold mobius
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have hit := notMem_mono (mem_powerset.1 ht) hi
  have hcard := card_le_card (mem_powerset.1 ht)
  rw [card_insert_of_notMem hi, card_insert_of_notMem hit,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    Nat.add_sub_add_right, pow_succ]
  ring

theorem inversion (f : Finset α → ℝ) (s : Finset α) :
    ∑ t ∈ s.powerset, mobius f t = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [mobius]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ih]
    have h : (∑ t ∈ s.powerset, mobius f (insert i t)) =
        ∑ t ∈ s.powerset, mobius (fun u => f (insert i u) - f u) t := by
      apply sum_congr rfl
      intro t ht
      exact mobius_insert f t i (notMem_mono (mem_powerset.1 ht) hi)
    rw [h, ih]
    ring

/-- Coefficient form of the intact-witness polynomial on a fixed successful
auxiliary sample. Use u_i = η_i z_i. A missed witness contains i with u_i = -1. -/
theorem witness_zero (s T : Finset α) (u : α → ℝ) (b : ℕ) (i : α)
    (hi : i ∉ s) (hit : i ∈ T) (hu : u i = -1) :
    (∑ t ∈ (insert i s).powerset,
      if (t \ T).card ≤ b then ∏ j ∈ t, u j else 0) = 0 := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  have he : insert i t \ T = t \ T := by
    ext j
    by_cases h : j = i
    · simp [h, hit]
    · simp [h]
  rw [he, prod_insert (notMem_mono (mem_powerset.1 ht) hi), hu]
  split <;> ring

/-- A directed bit makes η_i χ_i = -1, leaving just the top level. -/
theorem directed_level (s : Finset α) (u : α → ℝ) (t : ℕ) (i : α)
    (hi : i ∉ s) (hu : u i = -1) :
    (∑ a ∈ (insert i s).powerset, if a.card ≤ t then ∏ j ∈ a, u j else 0) =
    (∑ a ∈ s.powerset, if a.card = t then ∏ j ∈ a, u j else 0) := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have h := notMem_mono (mem_powerset.1 ha) hi
  rw [prod_insert h, card_insert_of_notMem h, hu]
  by_cases h₁ : a.card = t
  · simp [h₁]
  · have h₂ : a.card + 1 ≤ t ↔ a.card ≤ t := by omega
    rw [if_neg h₁, if_congr h₂ rfl rfl]
    split <;> ring
/-- Limited independence in finite expectation form. Taking the functions
to be individual bit indicators recovers the joint cylinder probabilities. -/
def LocalProduct (p : X → ℝ) (Y : α → X → Bool) (q : ℝ) (k : ℕ) : Prop :=
  ∀ (s : Finset α), s.card ≤ k → ∀ u : α → Bool → ℝ,
    (∑ x, p x * ∏ i ∈ s, u i (Y i x)) =
    ∏ i ∈ s, ((1-q) * u i false + q * u i true)

def mono (Y : α → X → Bool) (z : Bool → ℝ) (s : Finset α) (x : X) : ℝ :=
  ∏ i ∈ s, z (Y i x)

theorem local_gram (p : X → ℝ) (Y : α → X → Bool) (q : ℝ) (k : ℕ)
    (law : LocalProduct p Y q k) (z : Bool → ℝ)
    (center : (1-q)*z false + q*z true = 0)
    (s t : Finset α) (size : s.card + t.card ≤ k) :
    pair p (mono Y z s) (mono Y z t) =
      if s = t then ((1-q)*(z false)^2 + q*(z true)^2)^s.card else 0 := by
  let u := fun (A : Finset α) i b => if i ∈ A then z b else (1:ℝ)
  let h := fun i b => u s i b * u t i b
  have extend (x : X) (A : Finset α) (ha : A ⊆ s ∪ t) :
      mono Y z A x = ∏ i ∈ s ∪ t, u A i (Y i x) := by
    rw [← prod_subset ha (fun i _ hi => by simp [u, hi])]
    exact prod_congr rfl fun i hi => by simp [u, hi]
  have eq : pair p (mono Y z s) (mono Y z t) =
      ∏ i ∈ s ∪ t, ((1-q)*h i false + q*h i true) := by
    rw [← law _ ((card_union_le _ _).trans size) h]
    apply sum_congr rfl
    intro x _
    rw [extend x s subset_union_left, extend x t subset_union_right, ← prod_mul_distrib]
  rw [eq]
  split
  next he =>
    subst t
    rw [union_idempotent, ← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [h, u, hi, sq]
  next hne =>
    have diff : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hsame
      exact hne (Finset.ext hsame)
    obtain ⟨i,hi⟩ := diff
    have mem : i ∈ s ∪ t := by
      rw [mem_union]
      tauto
    apply prod_eq_zero mem
    by_cases hs : i ∈ s
    · have ht : i ∉ t := fun ht => hi (iff_of_true hs ht)
      simpa [h, u, hs, ht] using center
    · have ht := (mem_union.1 mem).resolve_left hs
      simpa [h, u, hs, ht] using center

variable [Fintype α]

private theorem subset_sum (s : Finset α) (f : Finset α → ℝ) :
    (∑ t, if t ⊆ s then f t else 0) = ∑ t ∈ s.powerset, f t := by
  rw [← sum_filter]
  congr 1
  ext
  simp

omit [DecidableEq α] [Fintype α] in
private theorem abs_mobius (f : Finset α → ℝ) (hf : ∀ s, |f s| ≤ 1) (s : Finset α) :
    |mobius f s| ≤ 2 ^ s.card := by
  unfold mobius
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro t _
      simp [abs_mul, abs_pow, hf t]
    _ = _ := by simp

/-- The full high-degree coefficient estimate of the hitting argument.
T is any selected witness of width w on each auxiliary outcome.
G is a real weight (use the hit indicator), with E[G²] ≤ 1.
For the threshold take test A = [j-b ≤ |A|]. The proof allows *any*
bounded test of the intersection. The selection can use every bit. -/
theorem witness_level (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (z : I → X → ℝ) (v : ℝ) (hv : 0 < v)
    (gram : ∀ i j, pair p (z i) (z j) = if i = j then v else 0)
    (G : X → ℝ) (hG : pair p G G ≤ 1)
    (S : I → Finset α) (T : X → Finset α) (j w : ℕ)
    (hS : ∀ i, (S i).card = j) (hT : ∀ x, (T x).card ≤ w)
    (test : Finset α → ℝ) (ht : ∀ A, |test A| ≤ 1) :
    (∑ i, pair p (fun x => G x * test (S i ∩ T x)) (z i) ^ 2)
    ≤ (2^j * (2^w)^2) * (v * 2^w) := by
  let c := fun (i : I) (a : Finset α) =>
    if a ⊆ S i then (if a.card ≤ w then mobius test a else 0) else 0
  let g := fun (a : Finset α) (x : X) => if a ⊆ T x then G x else 0
  have row : ∀ i, (∑ a, c i a ^ 2) ≤ 2^j * (2^w)^2 := by
    intro i
    calc
      _ ≤ ∑ a, if a ⊆ S i then ((2:ℝ)^w)^2 else 0 := by
        apply sum_le_sum
        intro a _
        dsimp only [c]
        by_cases ha : a ⊆ S i
        · rw [if_pos ha, if_pos ha]
          split
          next hw =>
            have hu := (abs_mobius test ht a).trans
              (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw)
            simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
          next => simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ((2:ℝ)^w)
        · simp [ha]
      _ = _ := by
        rw [subset_sum (S i) (fun _ => ((2:ℝ)^w)^2)]
        simp [hS]
  have mass : (∑ a, pair p (g a) (g a)) ≤ 2^w := by
    unfold pair
    rw [sum_comm]
    calc
      _ ≤ ∑ x, (2:ℝ)^w * (p x * (G x * G x)) := by
        apply sum_le_sum
        intro x _
        have eq : (∑ a, p x * (g a x * g a x)) =
            ∑ a, if a ⊆ T x then p x * (G x * G x) else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases h : a ⊆ T x <;> simp [g, h]
        rw [eq, subset_sum (T x) (fun _ => p x * (G x * G x))]
        simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hT x))
          (mul_nonneg (hp x) (mul_self_nonneg _))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) hG
  have rep (i : I) (x : X) :
      ∑ a, c i a * g a x = G x * test (S i ∩ T x) := by
    rw [← inversion test (S i ∩ T x), ← subset_sum, mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : a ⊆ T x
    · have h' := (card_le_card h).trans (hT x)
      by_cases q : a ⊆ S i <;> simp [c, g, h, h', q, subset_inter_iff, mul_comm]
    · simp [c, g, h, subset_inter_iff]
  have key (i : I) :
      pair p (fun x => G x * test (S i ∩ T x)) (z i) =
      ∑ a, c i a * pair p (g a) (z i) := by
    simp only [pair, mul_sum]
    rw [sum_comm (s := (univ : Finset (Finset α)))]
    apply sum_congr rfl
    intro x _
    rw [← rep i x, sum_mul, mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  simp_rw [key]
  exact high_level p hp z v hv gram g c _ _ (by positivity) row mass

end Subsets

section Transfer
variable {α Y : Type} [DecidableEq α] [Fintype α] [Fintype Y]

/-- Product monomials with the coefficient from the entire index set. -/
def mon (u : α → X → ℝ) (s : Finset α) (x : X) := ∏ i ∈ s, u i x

def residual (p : X → ℝ) (u : α → X → ℝ) (T : X → Finset α)
    (G : X → ℝ) (b : ℕ) (s : Finset α) :=
  pair p (fun x => 1 - if (s \ T x).card ≤ b then G x else 0) (mon u s)

def GramTo (p : X → ℝ) (u : α → X → ℝ) (v : ℝ) (d : ℕ) : Prop :=
  ∀ s t : Finset α, s.card ≤ d → t.card ≤ d →
    pair p (mon u s) (mon u t) = if s = t then v^s.card else 0

omit [Fintype α] in
theorem product_gram (p : X → ℝ) (Y' : α → X → Bool) (q : ℝ) (d : ℕ)
    (law : LocalProduct p Y' q (2*d)) (z : Bool → ℝ)
    (center : (1-q)*z false + q*z true = 0) :
    GramTo p (fun i x => z (Y' i x)) ((1-q)*(z false)^2+q*(z true)^2) d := by
  intro s t hs ht
  exact local_gram p Y' q _ law z center s t (by omega)

theorem mean_mon (p : X → ℝ) (u : α → X → ℝ) (v : ℝ)
    (gram : GramTo p u v (Fintype.card α)) (s : Finset α) :
    pair p (fun _ => 1) (mon u s) = if s = ∅ then 1 else 0 := by
  have h := gram ∅ s (by simp) (card_le_univ s)
  simpa [pair, mon, eq_comm] using h

omit [Fintype Y] in
/-- The selected witness may vary with the entire auxiliary outcome x.
On a miss y each nonzero sample weight has a cancelling coordinate. -/
theorem residual_one (p : X → ℝ) (u : α → X → ℝ) (v : ℝ)
    (gram : GramTo p u v (Fintype.card α))
    (T : X → Finset α) (G : X → ℝ) (b : ℕ) (z : α → Y → ℝ) (y : Y)
    (cancel : ∀ x, G x ≠ 0 → ∃ i ∈ T x, u i x * z i y = -1) :
    expand (mon z) (residual p u T G b) y = 1 := by
  let f := fun (s : Finset α) (x : X) => if (s \ T x).card ≤ b then G x else 0
  have split (s : Finset α) : residual p u T G b s =
      (if s = ∅ then 1 else 0) - pair p (f s) (mon u s) := by
    rw [← mean_mon p u v gram s]
    unfold residual pair
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    dsimp only [f]
    ring
  have vanish : (∑ s, pair p (f s) (mon u s) * mon z s y) = 0 := by
    simp only [pair, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    by_cases h : G x = 0
    · simp [f, h]
    obtain ⟨i,hi,hu⟩ := cancel x h
    have a := witness_zero (univ.erase i) (T x) (fun j => u j x * z j y)
      b i (notMem_erase i _) hi hu
    rw [insert_erase (mem_univ i), powerset_univ] at a
    rw [← mul_zero (p x * G x), ← a, mul_sum]
    apply sum_congr rfl
    intro s _
    dsimp only [f, mon]
    rw [prod_mul_distrib]
    split <;> ring
  unfold expand
  simp_rw [split, sub_mul]
  rw [sum_sub_distrib, vanish, sub_zero]
  simp [ite_mul, mon]

def levelCost (v e : ℝ) (b w j : ℕ) : ℝ :=
  if j ≤ b then v^j * e else (2^j * (2^w)^2) * (v^j * 2^w)

theorem residual_bound (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (u : α → X → ℝ) (v : ℝ) (hv : 0 < v) (gram : GramTo p u v (Fintype.card α))
    (T : X → Finset α) (G : X → ℝ) (b w j : ℕ)
    (width : ∀ x, (T x).card ≤ w) (mass : pair p G G ≤ 1) :
    (∑ s ∈ powersetCard j (univ : Finset α), residual p u T G b s ^ 2)
      ≤ levelCost v (pair p (fun x => 1-G x) (fun x => 1-G x)) b w j := by
  let L := powersetCard j (univ : Finset α)
  let S := fun i : ↥L => i.val
  have hs (i : ↥L) : (S i).card = j := (mem_powersetCard.1 i.property).2
  have hgram (i k : ↥L) :
      pair p (mon u (S i)) (mon u (S k)) = if i = k then v^j else 0 := by
    rw [gram _ _ (card_le_univ _) (card_le_univ _), hs]
    have e : S i = S k ↔ i = k := ⟨Subtype.ext, congrArg S⟩
    rw [if_congr e rfl rfl]
  rw [← sum_coe_sort L (fun s => residual p u T G b s ^ 2)]
  unfold levelCost
  split
  next hj =>
    have h (i : ↥L) : residual p u T G b (S i) =
        pair p (fun x => 1-G x) (mon u (S i)) := by
      have small (x : X) : (S i \ T x).card ≤ b :=
        (card_le_card sdiff_subset).trans ((hs i).le.trans hj)
      simp [residual, small]
    change (∑ i : ↥L, residual p u T G b (S i) ^ 2) ≤ _
    simp_rw [h]
    exact bessel p _ hp _ _ (pow_pos hv j) hgram
  next hj =>
    let test := fun A : Finset α => if j ≤ b + A.card then (1:ℝ) else 0
    have ht (A : Finset α) : |test A| ≤ 1 := by unfold test; split <;> norm_num
    have h (i : ↥L) : residual p u T G b (S i) =
        -pair p (fun x => G x * test (S i ∩ T x)) (mon u (S i)) := by
      have nz : S i ≠ ∅ := by
        intro he
        have h0 := hs i
        rw [he, card_empty] at h0
        omega
      have hz := mean_mon p u v gram (S i)
      rw [if_neg nz] at hz
      rw [← zero_sub, ← hz]
      unfold residual pair
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      have hiff : (S i \ T x).card ≤ b ↔ j ≤ b + (S i ∩ T x).card := by
        have ha := card_sdiff_add_card_inter (S i) (T x)
        have hb := hs i
        omega
      dsimp only [test]
      rw [if_congr hiff rfl rfl]
      split <;> ring
    change (∑ i : ↥L, residual p u T G b (S i) ^ 2) ≤ _
    simp_rw [h, neg_sq]
    exact witness_level p hp _ _ (pow_pos hv j) hgram G mass S T j w hs width test ht

/-- End-to-end finite transfer. Below degree b+1 we also bound the constant
term by the squared L² norm of 1-G. For an indicator this is the auxiliary
failure probability. The resulting bound is slightly looser at degree zero. -/
theorem transfer (p : X → ℝ) (r : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hr : ∀ y, 0 ≤ r y)
    (u : α → X → ℝ) (z : α → Y → ℝ) (v a : ℝ) (hv : 0 < v) (ha : 0 ≤ a)
    (b w : ℕ) (gu : GramTo p u v (Fintype.card α)) (gz : GramTo r z a (b+w))
    (T : X → Finset α) (G : X → ℝ) (width : ∀ x, (T x).card ≤ w)
    (mass : pair p G G ≤ 1) (miss : Y → Prop) [DecidablePred miss]
    (cancel : ∀ y, miss y → ∀ x, G x ≠ 0 → ∃ i ∈ T x, u i x * z i y = -1) :
    (∑ y, if miss y then r y else 0) ≤
      ∑ j ∈ range (Fintype.card α + 1), if j ≤ b+w then
        a^j * levelCost v (pair p (fun x => 1-G x) (fun x => 1-G x)) b w j else 0 := by
  let Z := fun (s : Finset α) (y : Y) => if s.card ≤ b+w then mon z s y else 0
  let V := fun (s : Finset α) => if s.card ≤ b+w then a^s.card else 0
  let A := residual p u T G b
  have gram (s t : Finset α) :
      pair r (Z s) (Z t) = if s = t then V s else 0 := by
    by_cases hs : s.card ≤ b+w
    · by_cases ht : t.card ≤ b+w
      · simpa only [Z, V, if_pos hs, if_pos ht] using gz s t hs ht
      · have ne : s ≠ t := fun h => ht (h ▸ hs)
        simp [Z, pair, ht, ne]
    · simp [Z, V, pair, hs]
  have ok (y : Y) (hy : miss y) : expand Z A y = 1 := by
    rw [← residual_one p u v gu T G b z y (cancel y hy)]
    apply sum_congr rfl
    intro s _
    by_cases h : s.card ≤ b+w
    · simp [Z, A, h]
    · have hbig (x : X) : ¬ (s \ T x).card ≤ b := by
        have h1 := card_sdiff_add_card_inter s (T x)
        have h2 : (s ∩ T x).card ≤ w := (card_le_card inter_subset_right).trans (width x)
        omega
      have ne : s ≠ ∅ := by intro he; simp [he] at h
      have zero : residual p u T G b s = 0 := by
        simpa [residual, hbig, ne] using mean_mon p u v gu s
      simp [A, zero]
  apply (on_misses r hr Z V A gram miss ok).trans
  rw [← powerset_univ, sum_powerset, card_univ]
  apply sum_le_sum
  intro j _
  by_cases hj : j ≤ b+w
  · rw [if_pos hj]
    calc
      _ = a^j * ∑ s ∈ powersetCard j (univ : Finset α), A s ^ 2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro s hs
        simp only [V, (mem_powersetCard.1 hs).2, if_pos hj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (residual_bound p hp u v hv gu T G b w j width mass) (pow_nonneg ha _)
  · rw [if_neg hj]
    apply le_of_eq
    apply sum_eq_zero
    intro s hs
    simp [V, (mem_powersetCard.1 hs).2, hj]

/-- A DNF is represented by its family of terms. -/
def hit (family : Finset (Finset α)) (A : α → X → Bool) (x : X) : Prop :=
  ∃ t ∈ family, ∀ i ∈ t, A i x = true

/-- Finite hitting theorem before summing the geometric estimates. The only
distribution hypotheses are the indicated product and limited-product laws.
No witness, coefficient, Gram or truncation bounds are assumed here. -/
theorem finite_hitting (P : X → ℝ) (R : Y → ℝ) (hP : ∀ x, 0 ≤ P x) (hR : ∀ y, 0 ≤ R y)
    (U : α → X → Bool) (B : α → Y → Bool) (p q : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (b w : ℕ) (indU : LocalProduct P U p (2 * Fintype.card α))
    (indB : LocalProduct R B q (2*(b+w)))
    (family : Finset (Finset α)) (width : ∀ t ∈ family, t.card ≤ w)
    [DecidablePred (hit family U)] [DecidablePred (hit family B)] :
    (∑ y, if hit family B y then 0 else R y) ≤
      ∑ j ∈ range (Fintype.card α + 1), if j ≤ b+w then
        ((1-q)/q)^j * levelCost (p/(1-p))
          (∑ x, if hit family U x then 0 else P x) b w j else 0 := by
  classical
  let G := fun x => if hit family U x then (1:ℝ) else 0
  have chooseTerm (x : X) : ∃ t : Finset α, t.card ≤ w ∧
      (hit family U x → t ∈ family ∧ ∀ i ∈ t, U i x = true) := by
    by_cases h : hit family U x
    · obtain ⟨t,ht,hu⟩ := h
      exact ⟨t,width t ht,fun _ => ⟨ht,hu⟩⟩
    · exact ⟨∅,by simp,fun hx => (h hx).elim⟩
  let T := fun x => (chooseTerm x).choose
  have hw (x : X) : (T x).card ≤ w := (chooseTerm x).choose_spec.1
  let e := fun a : Bool => if a then (1:ℝ) else -(p/(1-p))
  let c := fun a : Bool => if a then (1-q)/q else (-1:ℝ)
  have dp : 0 < 1-p := sub_pos.mpr hp'
  have dq : 0 < 1-q := sub_pos.mpr hq'
  have he : (1-p)*e false + p*e true = 0 := by
    simp [e]
    field_simp
    ring
  have hc : (1-q)*c false + q*c true = 0 := by
    simp [c]
    field_simp
    ring
  have ve : (1-p)*e false ^ 2 + p*e true ^ 2 = p/(1-p) := by
    simp [e]
    field_simp
    ring
  have vc : (1-q)*c false ^ 2 + q*c true ^ 2 = (1-q)/q := by
    simp [c]
    field_simp
    ring
  have gu := product_gram P U p _ indU e he
  have gb := product_gram R B q _ indB c hc
  rw [ve] at gu
  rw [vc] at gb
  have pn : ∑ x, P x = 1 := by
    simpa using indU ∅ (by simp) (fun _ _ => 1)
  have mass : pair P G G ≤ 1 := by
    refine le_trans ?_ pn.le
    apply sum_le_sum
    intro x _
    by_cases h : hit family U x <;> simp [G, h, hP x]
  have complement : pair P (fun x => 1-G x) (fun x => 1-G x) =
      ∑ x, if hit family U x then 0 else P x := by
    apply sum_congr rfl
    intro x _
    by_cases h : hit family U x <;> simp [G, h]
  have dead (y : Y) (hy : ¬hit family B y) (x : X) (hx : G x ≠ 0) :
      ∃ i ∈ T x, e (U i x) * c (B i y) = -1 := by
    have hu : hit family U x := by by_contra h; simp [G, h] at hx
    obtain ⟨ht, h1⟩ := (chooseTerm x).choose_spec.2 hu
    by_contra h
    apply hy
    refine ⟨T x, ht, ?_⟩
    intro i hi
    cases hb : B i y with
    | true => rfl
    | false => exact (h ⟨i, hi, by simp [e, c, h1 i hi, hb]⟩).elim
  have result := transfer P R hP hR _ _ _ _ (div_pos hp dp) (div_pos dq hq).le
    b w gu gb T G hw mass (fun y => ¬hit family B y) dead
  rw [complement] at result
  simpa only [ite_not] using result

private theorem series (v a e : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a) (he : 0 ≤ e)
    (τ : ℝ) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/2) (small : 16*(a*v) ≤ τ) (b w n : ℕ) (hw : w ≤ b) :
    (∑ j ∈ range n, if j ≤ b+w then a^j * levelCost v e b w j else 0)
      ≤ 2*e + 2*τ^(b+1) := by
  let L := fun j : ℕ => 2 * e * (1/2:ℝ)^j
  let H := fun j : ℕ => 2 * τ^(max j (b+1))
  have step (j : ℕ) :
      (if j ≤ b+w then a^j * levelCost v e b w j else 0) +
      (L (j+1) + H (j+1)) ≤ L j + H j := by
    have low : 0 ≤ e * (1/2:ℝ)^j := by positivity
    have high : 0 ≤ τ^j := by positivity
    by_cases hj : j ≤ b
    · have hp := pow_le_pow_left₀ (mul_nonneg ha hv)
        (by linarith : a*v ≤ 1/2) j
      rw [mul_pow] at hp
      rw [if_pos (by omega : j ≤ b+w)]
      simp only [levelCost, if_pos hj, L, H, max_eq_right (by omega : j+1 ≤ b+1),
        max_eq_right (by omega : j ≤ b+1), pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hp he]
    · have hh : (if j ≤ b+w then a^j * levelCost v e b w j else 0) ≤ τ^j := by
        split
        next =>
          have hpow : (2:ℝ)^w ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
          simp only [levelCost, if_neg hj]
          calc
            _ ≤ a^j * (2^j * (2^j)^2 * (v^j * 2^j)) := by gcongr
            _ = (16*(a*v))^j := by
              rw [mul_pow, mul_pow, show (16:ℝ) = 2^4 by norm_num, ← pow_mul (2:ℝ) 4 j,
                Nat.mul_comm 4 j, pow_mul (2:ℝ) j 4]
              ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
        next => exact high
      simp only [L, H, max_eq_left (by omega : b+1 ≤ j+1),
        max_eq_left (by omega : b+1 ≤ j), pow_succ]
      linarith only [hh, low, high, mul_le_mul_of_nonneg_left ht1 high]
  have bound (m : ℕ) : (∑ j ∈ range m, if j ≤ b+w then a^j * levelCost v e b w j else 0)
      + (L m + H m) ≤ 2*e + 2*τ^(b+1) := by
    induction m with
    | zero => simp [L, H]
    | succ m ih => rw [sum_range_succ]; linarith only [ih, step m]
  exact (le_add_of_nonneg_right (by dsimp [L, H]; positivity)).trans (bound n)

theorem hitting_of_product_64 (P : X → ℝ) (R : Y → ℝ) (hP : ∀ x, 0 ≤ P x) (hR : ∀ y, 0 ≤ R y)
    (U : α → X → Bool) (B : α → Y → Bool) (q δ : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ)
    (b w : ℕ) (hw : w ≤ b) (hb : (1/4:ℝ)^b ≤ δ)
    (indU : LocalProduct P U (q/64) (2 * Fintype.card α))
    (indB : LocalProduct R B q (2*(b+w)))
    (family : Finset (Finset α)) (width : ∀ t ∈ family, t.card ≤ w)
    [DecidablePred (hit family U)] [DecidablePred (hit family B)]
    (good : (∑ x, if hit family U x then 0 else P x) ≤ δ/8) :
    (∑ y, if hit family B y then 0 else R y) < δ := by
  have hp : 0 < q/64 := by positivity
  have hp' : q/64 < 1 := by linarith
  have small : (1-q)/q * (q/64/(1-q/64)) ≤ 1/64 := by
    have den : 0 < 64-q := by linarith
    field_simp
    linarith
  have he : 0 ≤ ∑ x, if hit family U x then 0 else P x := by
    apply sum_nonneg
    intro x _
    split
    · exact le_rfl
    · exact hP x
  have main := finite_hitting P R hP hR U B (q/64) q hp hp' hq hq' b w
     indU indB family width
  have h := main.trans (series _ _ _ (div_pos hp (sub_pos.mpr hp')).le
    (div_pos (sub_pos.mpr hq') hq).le he (1/4) (by norm_num) (by norm_num) (by linarith only [small]) b w _ hw)
  rw [pow_succ] at h
  linarith only [h, good, hb, hδ]

/-- The transfer in Theorem 2, starting from the conclusion of the product
sample lemma. The integer b can be chosen by any rule satisfying the two
displayed conditions. No spread condition is needed for this implication. -/
theorem hitting_of_product (P : X → ℝ) (R : Y → ℝ) (hP : ∀ x, 0 ≤ P x) (hR : ∀ y, 0 ≤ R y)
    (U : α → X → Bool) (B : α → Y → Bool) (q δ : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hδ : 0 < δ)
    (b w : ℕ) (hw : w ≤ b) (hb : (1/16:ℝ)^b ≤ δ)
    (indU : LocalProduct P U (q/256) (2 * Fintype.card α))
    (indB : LocalProduct R B q (2*(b+w)))
    (family : Finset (Finset α)) (width : ∀ t ∈ family, t.card ≤ w)
    [DecidablePred (hit family U)] [DecidablePred (hit family B)]
    (good : (∑ x, if hit family U x then 0 else P x) ≤ δ/8) :
    (∑ y, if hit family B y then 0 else R y) < δ := by
  have hp : 0 < q/256 := by positivity
  have hp' : q/256 < 1 := by linarith
  have small : (1-q)/q * (q/256/(1-q/256)) ≤ 1/256 := by
    have den : 0 < 256-q := by linarith
    field_simp
    linarith
  have he : 0 ≤ ∑ x, if hit family U x then 0 else P x := by
    apply sum_nonneg
    intro x _
    split
    · exact le_rfl
    · exact hP x
  have main := finite_hitting P R hP hR U B (q/256) q hp hp' hq hq' b w
     indU indB family width
  have h := main.trans (series _ _ _ (div_pos hp (sub_pos.mpr hp')).le
    (div_pos (sub_pos.mpr hq') hq).le he (1/16) (by norm_num) (by norm_num) (by linarith only [small]) b w _ hw)
  rw [pow_succ] at h
  linarith only [h, good, hb, hδ]

end Transfer

section Truncation
variable {R : Type} [Semiring R] {n : ℕ}

def upper (M : Fin n → Fin n → R) (i j : Fin n) : R :=
  if i ≤ j then M i j else 0

def gramWith (conj : R → R) (M N : Fin n → Fin n → R) (i j : Fin n) : R :=
  ∑ k, M i k * conj (N j k)

/-- Entrywise identity T(YY*) = T(XY*) for Y = TX, including the diagonal. -/
theorem triangular (conj : R → R) (h0 : conj 0 = 0) (M : Fin n → Fin n → R) :
    upper (gramWith conj (upper M) (upper M)) = upper (gramWith conj M (upper M)) := by
  funext i j
  by_cases hij : i ≤ j
  · simp only [upper, if_pos hij, gramWith]
    apply sum_congr rfl
    intro k _
    by_cases hjk : j ≤ k
    · simp [hij.trans hjk]
    · simp [hjk, h0]
  · simp [upper, hij]

end Truncation
section Transcript
variable {M : Type}

/-- An adaptive binary comparison tree of depth at most d on the current
matrix. At a terminal all surviving entries have a common directed bit.
A masked matrix is zero away from the support of the current subproblem. -/
inductive Separates {B : Type} (bit : B → M → M)
    (masks : (M → M) → (M → M) → Prop) : ℕ → M → Prop
  | leaf {d A} (i : B) (ok : bit i A = A) : Separates bit masks d A
  | split {d A} {l r : M → M} (legal : masks l r)
      (left : Separates bit masks d (l A)) (right : Separates bit masks d (r A)) :
      Separates bit masks (d+1) A

/-- Each child inherits the directed-bit estimate. This formulation does
not need to assume that the norm of an arbitrary mask is contractive. -/
theorem transcript {B : Type} (cost : M → ℝ) (bit : B → M → M)
    (masks : (M → M) → (M → M) → Prop)
    (partition : ∀ l r, masks l r → ∀ A, cost A ≤ cost (l A) + cost (r A))
    (charge : ∀ l r, masks l r → ∀ A i,
      cost (bit i (l A)) ≤ 8 * cost (bit i A) ∧
      cost (bit i (r A)) ≤ 8 * cost (bit i A))
    {d : ℕ} {A : M} (tree : Separates bit masks d A)
    (u : ℝ) (hu : 0 ≤ u) (bound : ∀ i, cost (bit i A) ≤ u) :
    cost A ≤ 16^d * u := by
  induction tree generalizing u with
  | @leaf d A i ok =>
    have h := bound i
    rw [ok] at h
    exact h.trans (le_mul_of_one_le_left hu (one_le_pow₀ (by norm_num)))
  | @split d A l r legal _ _ ihl ihr =>
    have hn : 0 ≤ 8*u := mul_nonneg (by norm_num) hu
    have left := ihl (8*u) hn (fun i => (charge l r legal A i).1.trans
      (mul_le_mul_of_nonneg_left (bound i) (by norm_num)))
    have right := ihr (8*u) hn (fun i => (charge l r legal A i).2.trans
      (mul_le_mul_of_nonneg_left (bound i) (by norm_num)))
    exact (partition l r legal A).trans ((add_le_add left right).trans_eq (by ring))

/-- The gap estimate, given the norm comparison and the inner-product split. -/
theorem gap {B : Type} (cost : M → ℝ) (bit : B → M → M)
    (masks : (M → M) → (M → M) → Prop)
    (partition : ∀ l r, masks l r → ∀ A, cost A ≤ cost (l A) + cost (r A))
    (charge : ∀ l r, masks l r → ∀ A i,
      cost (bit i (l A)) ≤ 8 * cost (bit i A) ∧
      cost (bit i (r A)) ≤ 8 * cost (bit i A))
    {d t : ℕ} {A : M} (tree : Separates bit masks d A)
    (a b : ℝ) (split : a ≤ cost A + (a+b)/2)
    (bound : ∀ i, cost (bit i A) ≤ (1/2:ℝ)^t) :
    a - b ≤ 2 * 16^d * (1/2:ℝ)^t := by
  have hc := transcript cost bit masks partition charge tree ((1/2:ℝ)^t)
    (pow_nonneg (by norm_num) _) bound
  linarith only [hc, split]

end Transcript
#print axioms on_misses
#print axioms high_level
#print axioms inversion
#print axioms witness_zero
#print axioms directed_level
#print axioms witness_level
#print axioms local_gram
#print axioms product_gram
#print axioms transfer
#print axioms finite_hitting
#print axioms hitting_of_product
#print axioms hitting_of_product_64
#print axioms triangular
#print axioms gap
end SharpSpan
