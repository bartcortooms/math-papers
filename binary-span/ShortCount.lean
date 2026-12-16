import Pruning
import ShortEstimates

/-!
Short representations of a target. Only a kernel probability is needed for
each fixed nonzero vector. In particular we never assume independence of
two different matrix images. A random target gives the second moment.
-/

namespace SharpSpan
open Finset
noncomputable section

/-- The binary vector corresponding to a set of columns. -/
def shortInc {α : Type} [DecidableEq α] (T : Finset α) (i : α) : ZMod 2 :=
  if i ∈ T then 1 else 0

namespace ShortCount

variable {X I : Type} [Fintype X]

theorem mean_sum (s : Finset I) (f : X → I → ℝ) :
    uniformMean (fun x => ∑ i ∈ s, f x i) =
      ∑ i ∈ s, uniformMean (fun x => f x i) := by
  unfold uniformMean
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem mean_add (f g : X → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  unfold uniformMean
  rw [sum_add_distrib, add_div]

theorem mean_sub (f g : X → ℝ) :
    uniformMean (fun x => f x - g x) = uniformMean f - uniformMean g := by
  unfold uniformMean
  rw [sum_sub_distrib, sub_div]

theorem mean_mul (f : X → ℝ) (c : ℝ) :
    uniformMean (fun x => f x * c) = uniformMean f * c := by
  unfold uniformMean
  rw [← sum_mul]
  ring

theorem mean_const [Nonempty X] (c : ℝ) :
    uniformMean (fun _ : X => c) = c := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniformMean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem mean_prod {Y : Type} [Fintype Y] (f : X × Y → ℝ) :
    uniformMean f = uniformMean (fun i => uniformMean (fun j => f (i,j))) := by
  unfold uniformMean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv]
  ring

theorem exists_small [Nonempty X] (f : X → ℝ) (e : uniformMean f < 1) :
    ∃ x, f x < 1 := by
  by_contra! h
  have h1 : uniformMean (fun _ : X => (1:ℝ)) ≤ uniformMean f :=
    div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)
  rw [mean_const] at h1
  exact e.not_ge h1

variable {Ω α W : Type} [Fintype Ω] [DecidableEq α] [AddCommGroup W]
  [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

theorem inc_inj : Function.Injective (shortInc (α := α)) := by
  intro S T h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [shortInc]

theorem inc_ne {S : Finset α} (hs : S ≠ ∅) : shortInc S ≠ 0 := by
  have he : shortInc (∅ : Finset α) = 0 := by funext i; simp [shortInc]
  exact fun h => hs (inc_inj (h.trans he.symm))

variable (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W)

def flag (T : Finset α) (z : Ω × W) : ℝ :=
  if A z.1 (shortInc T) = z.2 then 1 else 0

def count (B : Finset (Finset α)) (z : Ω × W) :=
  ∑ T ∈ B, flag A T z

/-- The input hypothesis used by both the dependency and variance estimates. -/
def KernelLaw : Prop := ∀ x, x ≠ 0 →
    uniformMean (fun ω => if A ω x = 0 then (1:ℝ) else 0) =
      1 / (Fintype.card W : ℝ)

theorem pair (hA : KernelLaw A) (S T : Finset α) (hst : S ≠ T) :
    uniformMean (fun z => flag A S z * flag A T z) = (1/(Fintype.card W:ℝ))^2 := by
  have hs : shortInc S - shortInc T ≠ 0 :=
    sub_ne_zero.mpr (fun e => hst (inc_inj e))
  have key (ω : Ω) :
      uniformMean (fun u => flag A S (ω,u) * flag A T (ω,u)) =
      (if A ω (shortInc S - shortInc T) = 0 then (1:ℝ) else 0) *
        (1 / (Fintype.card W : ℝ)) := by
    simp only [uniformMean, flag, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, map_sub, sub_eq_zero]
    by_cases h : A ω (shortInc S) = A ω (shortInc T)
    · simp [h]
    · simp [h, Ne.symm h]
  rw [mean_prod]
  simp_rw [key]
  rw [mean_mul, hA _ hs, sq]

variable [Nonempty Ω]

theorem first (T : Finset α) :
    uniformMean (flag A T) = 1/(Fintype.card W:ℝ) := by
  rw [mean_prod]
  simp only [uniformMean, flag, sum_ite_eq, mem_univ, if_true]
  exact mean_const _

theorem second (hA : KernelLaw A) (S T : Finset α) :
    uniformMean (fun z => flag A S z * flag A T z) ≤
      (if S = T then 1/(Fintype.card W:ℝ) else 0) + (1/(Fintype.card W:ℝ))^2 := by
  by_cases h : S = T
  · subst T
    have eq : (fun z => flag A S z * flag A S z) = flag A S := by
      funext z
      unfold flag
      split <;> simp
    rw [eq, first, if_pos rfl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [if_neg h, zero_add]
    exact (pair A hA S T h).le

theorem moments (hA : KernelLaw A) (B : Finset (Finset α)) :
    let μ := (B.card:ℝ) * (1/(Fintype.card W:ℝ))
    uniformMean (count A B) = μ ∧
    uniformMean (fun z => (count A B z)^2) ≤ μ + μ^2 := by
  intro μ
  constructor
  · unfold count
    rw [mean_sum]
    simp only [first, sum_const, nsmul_eq_mul, μ]
  · have eq : (fun z => (count A B z)^2) =
        fun z => ∑ S ∈ B, ∑ T ∈ B, flag A S z * flag A T z := by
      funext z
      rw [count, sq, sum_mul]
      simp only [mul_sum]
    rw [eq, mean_sum]
    calc
      _ ≤ ∑ _S ∈ B, (1/(Fintype.card W:ℝ) + (B.card:ℝ) * (1/(Fintype.card W:ℝ))^2) := by
        apply sum_le_sum
        intro S hS
        rw [mean_sum]
        refine (sum_le_sum (fun T _ => second A hA S T)).trans_eq ?_
        rw [sum_add_distrib, sum_ite_eq, if_pos hS, sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        dsimp [μ]
        ring

def penalty (B : Finset (Finset α)) (z : Ω × W) : ℝ :=
  let μ := (B.card:ℝ) * (1/(Fintype.card W:ℝ))
  (count A B z - μ)^2 * (4/μ^2)

theorem mean_penalty (hA : KernelLaw A) (B : Finset (Finset α))
    (large : 4*(Fintype.card W:ℝ)*(Fintype.card W:ℝ) ≤ (B.card:ℝ)) :
    uniformMean (penalty A B) ≤ 1/(Fintype.card W:ℝ) := by
  let μ := (B.card:ℝ) * (1/(Fintype.card W:ℝ))
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hm : 4*(Fintype.card W:ℝ) ≤ μ := by
    dsimp [μ]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hw]
    exact large
  have mp : 0 < μ := (by positivity : 0 < 4*(Fintype.card W:ℝ)).trans_le hm
  obtain ⟨he,hqs⟩ := moments A hA B
  have variance : uniformMean (fun z => (count A B z - μ)^2) ≤ μ := by
    have iden (z) : (count A B z - μ)^2 =
        (count A B z)^2 - count A B z * (2*μ) + μ^2 := by ring
    simp_rw [iden]
    rw [mean_add, mean_sub, mean_mul, mean_const, he]
    dsimp [μ]
    linarith only [hqs]
  change uniformMean (fun z => (count A B z - μ)^2 * (4/μ^2)) ≤ _
  rw [mean_mul]
  refine (mul_le_mul_of_nonneg_right variance (by positivity : 0 ≤ 4/μ^2)).trans ?_
  calc
    _ = 4/μ := by field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ mp hw, one_mul]; exact hm

omit [Fintype Ω] [Nonempty Ω] in
theorem penalty_small (B : Finset (Finset α)) (z : Ω × W)
    (small : penalty A B z < 1) :
    let μ := (B.card:ℝ) * (1/(Fintype.card W:ℝ))
    0 < μ → μ < 2*count A B z ∧ 2*count A B z < 3*μ := by
  intro μ hp
  change (count A B z - μ)^2 * (4/μ^2) < 1 at small
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at small
  constructor
  · by_contra! h
    nlinarith only [small, mul_nonneg (sub_nonneg.mpr h) hp.le,
      sq_nonneg (μ - 2*count A B z)]
  · by_contra! h
    nlinarith only [small, mul_nonneg (sub_nonneg.mpr h) hp.le,
      sq_nonneg (2*count A B z - 3*μ)]


def kernelCost (S : Finset α) (z : Ω × W) : ℝ :=
  if S = ∅ then 0 else if A z.1 (shortInc S) = 0 then 1 else 0

theorem mean_kernelCost (hA : KernelLaw A) (S : Finset α) :
    uniformMean (kernelCost A S) ≤ 1/(Fintype.card W:ℝ) := by
  have key (ω : Ω) : uniformMean (fun u => kernelCost A S (ω,u)) =
      if S = ∅ then 0 else if A ω (shortInc S) = 0 then 1 else 0 :=
    mean_const (X := W) (kernelCost A S (ω,0))
  rw [mean_prod]
  simp_rw [key]
  by_cases he : S = ∅
  · simp only [if_pos he]
    rw [mean_const]
    positivity
  · simp only [if_neg he]
    exact (hA _ (inc_ne he)).le

def zeroCost (z : Ω × W) : ℝ := if (0 : W) = z.2 then 1 else 0

omit [DecidableEq α] [Module (ZMod 2) W] in
theorem mean_zeroCost :
    uniformMean (zeroCost (Ω := Ω) (W := W)) = 1/(Fintype.card W:ℝ) := by
  rw [mean_prod]
  simp only [uniformMean, zeroCost, sum_ite_eq, mem_univ, if_true]
  exact mean_const _

/-- Average a sum of the kernel indicators and normalized squared
deviations. Every summand is below one on the selected pair. -/
theorem good_pair (hA : KernelLaw A) (U : Finset (Finset α))
    (layer : Finset α → Finset (Finset α))
    (few : 3 * (U.card:ℝ) + 1 < (Fintype.card W:ℝ))
    (many : ∀ S ∈ U, 4*(Fintype.card W:ℝ)*(Fintype.card W:ℝ) ≤ ((layer S).card:ℝ)) :
    ∃ z : Ω × W, z.2 ≠ 0 ∧
      (∀ S ∈ U, S ≠ ∅ → A z.1 (shortInc S) ≠ 0 ∧ A z.1 (shortInc S) ≠ z.2) ∧
      ∀ S ∈ U, let μ := ((layer S).card:ℝ) * (1/(Fintype.card W:ℝ))
               μ < 2 * count A (layer S) z ∧ 2 * count A (layer S) z < 3 * μ := by
  let c := fun (z : Ω × W) (S : Finset α) => (kernelCost A S z + flag A S z) + penalty A (layer S) z
  let F := fun z => zeroCost z + ∑ S ∈ U, c z S
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have avg : uniformMean F < 1 := by
    unfold F
    rw [mean_add, mean_zeroCost, mean_sum]
    calc
      _ ≤ 1/(Fintype.card W:ℝ) + ∑ _S ∈ U, (1/(Fintype.card W:ℝ) + 1/(Fintype.card W:ℝ) + 1/(Fintype.card W:ℝ)) := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro S hS
        dsimp only [c]
        rw [mean_add,mean_add,first]
        exact add_le_add (add_le_add (mean_kernelCost A hA S) le_rfl) (mean_penalty A hA _ (many S hS))
      _ = (3 * (U.card:ℝ) + 1)/(Fintype.card W:ℝ) := by
        rw [sum_const,nsmul_eq_mul]
        ring
      _ < 1 := by rwa [div_lt_iff₀ hw, one_mul]
  obtain ⟨z,hz⟩ := exists_small F avg
  change zeroCost z + ∑ S ∈ U, c z S < 1 at hz
  have zpos : 0 ≤ zeroCost z := by unfold zeroCost; split <;> norm_num
  have kpos (S : Finset α) : 0 ≤ kernelCost A S z := by
    unfold kernelCost
    split
    · exact le_rfl
    · split <;> norm_num
  have ppos (B : Finset (Finset α)) : 0 ≤ penalty A B z := by
    dsimp [penalty]
    positivity
  have fpos (S) : 0 ≤ flag A S z := by unfold flag; split <;> norm_num
  have cpos (S) (_ : S ∈ U) : 0 ≤ c z S := add_nonneg (add_nonneg (kpos S) (fpos S)) (ppos _)
  have hc (S) (hs : S ∈ U) : (kernelCost A S z + flag A S z) + penalty A (layer S) z < 1 :=
    (single_le_sum cpos hs).trans_lt ((le_add_of_nonneg_left zpos).trans_lt hz)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h
    have low : 1 ≤ zeroCost z + ∑ S ∈ U, c z S := by
      have e : zeroCost z = 1 := if_pos h.symm
      rw [e]
      exact le_add_of_nonneg_right (sum_nonneg cpos)
    exact hz.not_ge low
  · intro S hs ne
    have sm : kernelCost A S z + flag A S z < 1 :=
      (le_add_of_nonneg_right (ppos _)).trans_lt (hc S hs)
    constructor
    · intro h
      have bad : kernelCost A S z = 1 := by simp [kernelCost,ne,h]
      linarith only [bad,sm,fpos S]
    · intro h
      have bad : flag A S z = 1 := by simp [flag,h]
      linarith only [bad,sm,kpos S]
  · intro S hs
    have low : 0 < ((layer S).card:ℝ) :=
      lt_of_lt_of_le (by positivity) (many S hs)
    exact penalty_small A _ z ((le_add_of_nonneg_left (add_nonneg (kpos S) (fpos S))).trans_lt (hc S hs))
      (by positivity)

omit [Fintype Ω] [Nonempty Ω] [Fintype W] in
theorem card_count (z : Ω × W) (B : Finset (Finset α)) :
    count A B z = ((B.filter (fun T => A z.1 (shortInc T) = z.2)).card:ℝ) := by
  simp only [count, flag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]


end ShortCount

open ShortCount

/-- At the manuscript's parameters some matrix has no short dependency,
and one nonzero target has a spread law of short representations. The law
is uniform on the full fiber B of sets of size 32 L mapping to that target. -/
theorem short_representations {Ω α W : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [DecidableEq α] [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] [DecidableEq W] {L : ℕ}
    (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (hW : (Fintype.card W : ℝ) = (Fintype.card α : ℝ)^(4*L))
    (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W)
    (kernel : ∀ x, x ≠ 0 → uniformMean (fun ω => if A ω x = 0 then (1:ℝ) else 0)
      = 1/(Fintype.card W:ℝ)) :
    ∃ (ω : Ω) (u : W), u ≠ 0 ∧
      (∀ S : Finset α, S.card ≤ 2*L → S ≠ ∅ → A ω (shortInc S) ≠ 0 ∧ A ω (shortInc S) ≠ u) ∧
      ∃ B : Finset (Finset α), B.Nonempty ∧
        (∀ T, T ∈ B ↔ T.card = 32*L ∧ A ω (shortInc T) = u) ∧
        (∀ S : Finset α, S.card ≤ 2*L →
          ((B.filter (fun T => S ⊆ T)).card:ℝ) ≤
            (B.card:ℝ) * (1/(2^27*(L:ℝ)))^S.card) := by
  obtain ⟨few,many,ratio⟩ := short_estimates hL hm _ hW
  obtain ⟨z,nz,ind,near⟩ := good_pair A kernel (shortSmall α L) (shortLayer (32*L)) few many
  let B := ((univ : Finset α).powersetCard (32*L)).filter
    (fun T => A z.1 (shortInc T) = z.2)
  have he (S : Finset α) :
      count A (shortLayer (32*L) S) z = ((B.filter (fun T => S ⊆ T)).card:ℝ) := by
    rw [card_count]
    have eq : (shortLayer (32*L) S).filter (fun T => A z.1 (shortInc T) = z.2) =
        B.filter (fun T => S ⊆ T) := by
      ext T
      simp only [B, shortLayer, mem_filter]
      exact and_right_comm
    rw [eq]
  have zero : ∅ ∈ shortSmall α L := by simp [shortSmall]
  have h0 := (near ∅ zero).1
  rw [he, show B.filter (fun T => ∅ ⊆ T) = B from filter_true_of_mem (fun T _ => empty_subset T)] at h0
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  refine ⟨z.1,z.2,nz,?_,B,?_,?_,?_⟩
  · intro S hs
    exact ind S (mem_filter.mpr ⟨mem_univ _,hs⟩)
  · have hn : (0:ℝ) < (B.card:ℝ) := by
      have hh : (0:ℝ) ≤ ((shortLayer (32*L) (∅ : Finset α)).card:ℝ) *
          (1/(Fintype.card W:ℝ)) := by positivity
      linarith only [h0, hh]
    exact card_pos.mp (by exact_mod_cast hn)
  · intro T
    simp [B]
  · intro S hs
    by_cases ne : S = ∅
    · simp [ne]
    have ins : S ∈ shortSmall α L := mem_filter.mpr ⟨mem_univ _,hs⟩
    have hu := (near S ins).2
    rw [he] at hu
    let r : ℝ := (1/(2^27*(L:ℝ)))^S.card
    have ht := mul_le_mul_of_nonneg_right (ratio S ins ne)
      (by positivity : 0 ≤ 1/(Fintype.card W:ℝ))
    have hz := mul_le_mul_of_nonneg_right h0.le (show 0 ≤ r by dsimp [r]; positivity)
    dsimp [r] at hz
    linarith only [hu,ht,hz]

#print axioms short_representations

variable {α W : Type} [DecidableEq α] [AddCommGroup W] [Module (ZMod 2) W]

/-- In column notation, the map on a binary indicator is a subset sum. -/
theorem shortInc_sum (A : (α → ZMod 2) →ₗ[ZMod 2] W) (S : Finset α) :
    (∑ i ∈ S, A (shortInc {i})) = A (shortInc S) := by
  rw [← map_sum]
  apply congrArg A
  funext i
  simp [Finset.sum_apply, shortInc]

theorem shortInc_span (A : (α → ZMod 2) →ₗ[ZMod 2] W) (S : Finset α)
    {u : W} (h : A (shortInc S) = u) :
    u ∈ Submodule.span (ZMod 2) ((fun i => A (shortInc {i})) '' (S : Set α)) := by
  rw [← h, ← shortInc_sum A S]
  exact Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨i,hi,rfl⟩)

end
end SharpSpan
