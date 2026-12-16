import PruningDegree
import PruningAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Winner pruning by random affine tests. For a fixed winner, if its expected
multiplicity is at most one, the second moment is at most twice the first
moment. This converts the rank bound on distinct winners to a mass bound.
-/
namespace SharpSpan
open Finset
noncomputable section

def uniformMean {A : Type} [Fintype A] (f : A → ℝ) :=
  (∑ x, f x) / Fintype.card A

private theorem mean_sum {A I : Type} [Fintype A] (s : Finset I) (f : A → I → ℝ) :
    uniformMean (fun x => ∑ i ∈ s, f x i) =
      ∑ i ∈ s, uniformMean (fun x => f x i) := by
  unfold uniformMean
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem mean_le {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {a : ℝ}
    (h : ∀ x, f x ≤ a) : uniformMean f ≤ a := by
  have hp : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [uniformMean, div_le_iff₀ hp]
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

abbrev Cube (h : ℕ) := Fin h → ZMod 2
abbrev Maps (V : Type) (h : ℕ) := V × (Fin h → V)

variable {h t : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

private theorem first_mean (x : Cube h) (f : V → ℝ) :
    uniformMean (fun d : Maps V h => f (affineEval d x)) = uniformMean f := by
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : (0:ℝ) < Fintype.card (Maps V h) := by exact_mod_cast Fintype.card_pos
  rw [uniformMean, uniformMean, div_eq_div_iff hd.ne' hp.ne', mul_comm (∑ a, f a)]
  exact affineEval_sum x f

private theorem pair_mean {x y : Cube h} (hxy : x ≠ y) (f : V → ℝ) :
    uniformMean (fun d : Maps V h => f (affineEval d x) * f (affineEval d y)) =
    (uniformMean f)^2 := by
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : (0:ℝ) < Fintype.card (Maps V h) := by exact_mod_cast Fintype.card_pos
  rw [uniformMean, uniformMean, div_pow, div_eq_div_iff hd.ne' (pow_pos hp _).ne',
    mul_comm ((∑ a, f a)^2)]
  have he := affineEval_pair_sum hxy (fun a b => f a * f b)
  simp_rw [← mul_sum, ← sum_mul] at he
  rw [sq (∑ a, f a)]
  exact he

private theorem cube_card (h : ℕ) : Fintype.card (Cube h) = 2^h := by
  unfold Cube
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem multiplicity (f : V → ℝ) (bit : ∀ a, f a = 0 ∨ f a = 1)
    (small : 2^h * uniformMean f ≤ 1) :
    let n := fun d : Maps V h => ∑ x, f (affineEval d x)
    uniformMean (fun d => 4 * n d - (n d)^2) ≥ 2 * (2^h * uniformMean f) := by
  intro n
  let g := fun (d : Maps V h) x => f (affineEval d x)
  have nn : 0 ≤ uniformMean f := by
    refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
    rcases bit i with h0|h0 <;> simp [h0]
  have one : uniformMean n = 2^h * uniformMean f := by
    rw [show n = fun d => ∑ x, g d x from rfl, mean_sum]
    simp only [g, first_mean, sum_const, card_univ, cube_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have two : uniformMean (fun d => (n d)^2) ≤ 2^h * (2 * uniformMean f) := by
    have hex : (fun d => (n d)^2) = fun d => ∑ x, ∑ y, g d x * g d y := by
      funext d
      simp only [n, g, sq, sum_mul, mul_sum]
      exact sum_comm
    rw [hex, mean_sum, show (2:ℝ)^h * (2 * uniformMean f) =
        ∑ _x : Cube h, (2 * uniformMean f) by
          simp only [sum_const,card_univ,cube_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]]
    refine sum_le_sum fun x _ => ?_
    rw [mean_sum]
    calc
      _ ≤ ∑ y : Cube h, ((if x = y then uniformMean f else 0) + (uniformMean f)^2) := by
        apply sum_le_sum
        intro y _
        by_cases e : x = y
        · subst y
          have ge : (fun d => g d x * g d x) = fun d => g d x := by
            funext d
            rcases bit (affineEval d x) with h0|h0 <;> simp [g,h0]
          rw [ge, if_pos rfl, show uniformMean (fun d => g d x) = uniformMean f
            from first_mean x f]
          exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [if_neg e, zero_add]
          exact (pair_mean e f).le
      _ ≤ 2 * uniformMean f := by
        rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _),
          sum_const,card_univ,cube_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        nlinarith only [mul_le_mul_of_nonneg_right small nn]
  have move : uniformMean (fun d => 4 * n d - (n d)^2) =
      4 * uniformMean n - uniformMean (fun d => (n d)^2) := by
    unfold uniformMean
    rw [sum_sub_distrib, ← mul_sum, sub_div, mul_div_assoc]
  rw [move,one]
  linarith only [two]



variable {I : Type} [LinearOrder I] [Fintype I]

def wins (w : V → I) (i : I) (v : V) : ℝ := if w v = i then 1 else 0
def winMass (w : V → I) (i : I) := uniformMean (wins w i)
def rankBudget (h t : ℕ) :=
  ((univ : Finset (Fin h)).powerset.filter (fun a => a.card ≤ t)).card

omit [Fintype V] [Fintype I] in
private theorem winRank (w : V → I) (P : I → V → ZMod 2)
    (diag : ∀ v, P (w v) v = 1) (tri : ∀ i v, i < w v → P i v = 0)
    (d : Maps V h) (deg : ∀ i, LowDegree (fun x => P i (affineEval d x)) t) :
    (univ.image (fun x => w (affineEval d x))).card ≤ rankBudget h t := by
  let S := univ.image (fun x => w (affineEval d x))
  have pre (i : ↥S) : ∃ x, w (affineEval d x) = i.val := by
    obtain ⟨x, _, hx⟩ := mem_image.mp i.property
    exact ⟨x,hx⟩
  choose u hu using pre
  change S.card ≤ _
  rw [← Fintype.card_coe S]
  apply triangular_count (fun i : ↥S => fun x => P i.val (affineEval d x)) u
  · intro i
    exact (hu i) ▸ diag (affineEval d (u i))
  · intro i j ij
    apply tri
    rw [hu]
    exact ij
  · exact fun i => deg i.val

omit [Module (ZMod 2) V] in
private theorem totalMass (w : V → I) : ∑ i, winMass w i = 1 := by
  have he := mean_sum (univ : Finset I) (fun v i => wins w i v)
  unfold winMass
  rw [← he]
  have hp : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformMean, wins, hp]

/-- Every discarded winner has expected affine multiplicity at most one.
The total mass discarded is at most twice the normalized rank budget. -/
theorem prune_budget (w : V → I) (P : I → V → ZMod 2)
    (diag : ∀ v, P (w v) v = 1) (tri : ∀ i v, i < w v → P i v = 0)
    (deg : ∀ d : Maps V h, ∀ i, LowDegree (fun x => P i (affineEval d x)) t) :
    ∃ K : Finset I, K.card ≤ 2^h ∧
     2^h * (∑ i ∈ Kᶜ, winMass w i) ≤ 2 * (rankBudget h t : ℝ) := by
  classical
  let K := univ.filter (fun i => 1 < 2^h * winMass w i)
  have nn (i : I) : 0 ≤ winMass w i := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro v _
    unfold wins
    split <;> norm_num
  have hK : (K.card:ℝ) ≤ (2:ℝ)^h := by
    calc
      _ = ∑ _i ∈ K, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ K, 2^h * winMass w i :=
        sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ ∑ i, 2^h * winMass w i := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun i _ _ => mul_nonneg (by positivity) (nn i))
      _ = _ := by rw [← mul_sum, totalMass, mul_one]
  refine ⟨K, by exact_mod_cast hK, ?_⟩
  let N := fun (d : Maps V h) i => ∑ x, wins w i (affineEval d x)
  let score := fun d i => 4 * N d i - (N d i)^2
  have global : uniformMean (fun d => ∑ i ∈ Kᶜ, score d i) ≤
      4 * (rankBudget h t : ℝ) := by
    apply mean_le
    intro d
    let S := univ.image (fun x => w (affineEval d x))
    calc
      _ ≤ ∑ i ∈ Kᶜ, (if i ∈ S then (4:ℝ) else 0) := by
        apply sum_le_sum
        intro i _
        split
        · dsimp [score]
          nlinarith [sq_nonneg (N d i - 2)]
        · next hi =>
          have hz : N d i = 0 := by
            refine sum_eq_zero fun x _ => if_neg ?_
            exact fun e => hi (mem_image.mpr ⟨x,mem_univ _,e⟩)
          simp [score,hz]
      _ = (((Kᶜ ∩ S).card:ℕ):ℝ) * 4 := by
        rw [← sum_filter, sum_const,nsmul_eq_mul,filter_mem_eq_inter]
      _ ≤ _ := by
        have le : (Kᶜ ∩ S).card ≤ rankBudget h t :=
          (card_le_card inter_subset_right).trans (winRank w P diag tri d (deg d))
        have le' : ((Kᶜ ∩ S).card : ℝ) ≤ (rankBudget h t : ℝ) := by exact_mod_cast le
        linarith
  rw [mean_sum] at global
  have lower : (∑ i ∈ Kᶜ, 2 * (2^h * winMass w i)) ≤
      ∑ i ∈ Kᶜ, uniformMean (fun d => score d i) := by
    refine sum_le_sum fun i hi => ?_
    have small : 2^h * winMass w i ≤ 1 := le_of_not_gt fun e =>
      (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact multiplicity (wins w i) (fun v => by unfold wins; split <;> simp) small
  rw [← mul_sum, ← mul_sum] at lower
  linarith only [lower, global]


private theorem weighted_budget (h t : ℕ) :
    rankBudget h t * 16^h ≤ 16^t * 17^h := by
  let U := (univ : Finset (Fin h))
  let A := U.powerset.filter (fun a => a.card ≤ t)
  have he : (17:ℕ)^h = ∑ a ∈ U.powerset, (16:ℕ)^(U \ a).card := by
    have e := prod_add (fun _ : Fin h => (1:ℕ)) (fun _ => 16) U
    simp only [prod_const_one, one_mul, prod_const,
      show U.card = h from by simp [U], show 1+16 = (17:ℕ) from rfl] at e
    exact e
  calc
    _ = ∑ _a ∈ A, (16:ℕ)^h := by rw [sum_const, smul_eq_mul]; rfl
    _ ≤ ∑ a ∈ A, 16^t * 16^(U \ a).card := by
      apply sum_le_sum
      intro a ha
      rw [← pow_add]
      have ht := (mem_filter.mp ha).2
      have hh := card_sdiff_add_card_eq_card (show a ⊆ U from subset_univ a)
      rw [show U.card = h from by simp [U]] at hh
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ a ∈ U.powerset, 16^t * 16^(U \ a).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum, he]

theorem rank_budget_bound (t b : ℕ) :
    let h := 16*(t+b+1)
    2 * rankBudget h t * 2^b ≤ 2^h := by
  intro h
  have he : (17:ℕ)^h ≤ 2^(66*(t+b+1)) := by
    rw [show h = 16*(t+b+1) from rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 16^h from by positivity)
  calc
    _ = 2^(b+1) * (rankBudget h t * 16^h) := by rw [pow_succ]; ring
    _ ≤ 2^(b+1) * (16^t * 2^(66*(t+b+1))) :=
      Nat.mul_le_mul_left _ ((weighted_budget h t).trans (Nat.mul_le_mul_left _ he))
    _ = 2^(b+1+4*t+66*(t+b+1)) := by
      rw [pow_add _ (b+1+4*t), pow_add _ (b+1), pow_mul _ 4 t]
      norm_num [mul_assoc]
    _ ≤ 2^(h+4*h) := Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
    _ = _ := by rw [pow_add,pow_mul _ 4]; norm_num

/-- At most 2^h prioritized offers suffice, with missed mass at most 2^(-b). -/
theorem prune_low_degree (b : ℕ) (w : V → I) (P : I → V → ZMod 2)
    (diag : ∀ v, P (w v) v = 1) (tri : ∀ i v, i < w v → P i v = 0)
    (deg : ∀ d : Maps V (16*(t+b+1)), ∀ i, LowDegree (fun x => P i (affineEval d x)) t) :
    ∃ K : Finset I, K.card ≤ 2^(16*(t+b+1)) ∧
        (∑ i ∈ Kᶜ, winMass w i) ≤ 1 / 2^b := by
  obtain ⟨K,hK,hm⟩ := prune_budget w P diag tri deg
  refine ⟨K,hK,?_⟩
  let l := 16*(t+b+1)
  have bound : 2 * (rankBudget l t : ℝ) * 2^b ≤ 2^l := by
    exact_mod_cast rank_budget_bound t b
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^l from by positivity)
  rw [← mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans bound

omit [Fintype V] in
theorem affine_bit (a : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (d : Maps V h) :
    LowDegree (fun x => a (affineEval d x) + c) 1 := by
  have he : (fun x => a (affineEval d x) + c) =
      fun x : Cube h => (a d.1 + (∑ i, (a (d.2 i)) * x i)) + c := by
    funext x
    simp only [affineEval,map_add,map_sum,map_smul,smul_eq_mul]
    simp_rw [mul_comm (x _) (a _)]
  rw [he]
  have hs := LowDegree.sum univ (fun i (x : Cube h) => a (d.2 i) * x i)
    (fun i _ => (LowDegree.var i).smul (a (d.2 i)))
  exact ((LowDegree.const (a d.1) 1).add hs).add (LowDegree.const c 1)

/-- The affine-list lemma, with arbitrary finite seed dimension. The order
on I is offer priority, highest score first, with ties already broken. -/
theorem prune_affine {J : Type} (b : ℕ)
    (a : J → V →ₗ[ZMod 2] ZMod 2) (c : J → ZMod 2)
    (offers : I → Finset J) (width : ∀ i, (offers i).card ≤ t) (w : V → I)
    (available : ∀ v, ∏ j ∈ offers (w v), (a j v + c j) = 1)
    (first : ∀ i v, i < w v → ∏ j ∈ offers i, (a j v + c j) = 0) :
    ∃ K : Finset I, K.card ≤ 2^(16*(t+b+1)) ∧
        (∑ i ∈ Kᶜ, winMass w i) ≤ 1 / 2^b := by
  refine prune_low_degree b w (fun i v => ∏ j ∈ offers i, (a j v + c j))
    available first ?_
  intro d i
  exact (LowDegree.prod (offers i) (fun j x => a j (affineEval d x) + c j)
     (fun j _ => affine_bit (a j) (c j) d)).mono (by simpa using width i)

/-- An edge is covered if either endpoint has all three of its bits set. -/
def edgeBit {J : Type} (a : J → Bool → Fin 3 → V →ₗ[ZMod 2] ZMod 2) (j : J) (v : V) :=
  let u := ∏ k, a j false k v
  let z := ∏ k, a j true k v
  u + z + u*z

private theorem degree_or {f g : Cube h → ZMod 2} (x : LowDegree f 3) (y : LowDegree g 3) :
    LowDegree ((f+g) + f*g) 6 := by
  have prod := x.mul y
  rw [show (3:ℕ)+3 = 6 by decide] at prod
  exact ((x.add y).mono (by decide : 3 ≤ 6)).add prod

omit [Fintype V] in
theorem degree_edge {J : Type} (a : J → Bool → Fin 3 → V →ₗ[ZMod 2] ZMod 2)
    (j : J) (d : Maps V h) :
    LowDegree (fun x => edgeBit a j (affineEval d x)) 6 := by
  let g := fun b (x : Cube h) => ∏ k, a j b k (affineEval d x)
  have both (b : Bool) : LowDegree (g b) 3 := by
    have e (k : Fin 3) : LowDegree (fun x => a j b k (affineEval d x)) 1 := by
      simpa only [add_zero] using affine_bit (a j b k) 0 d
    have q := LowDegree.prod univ (fun k x => a j b k (affineEval d x))
      (fun k _ => e k)
    rw [card_univ,Fintype.card_fin,Nat.mul_one] at q
    exact q
  have H : (fun x => edgeBit a j (affineEval d x)) =
      (g false + g true) + g false * g true := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, edgeBit, g]
  rw [H]
  exact degree_or (both false) (both true)

theorem prune_cover {J : Type} (b : ℕ)
    (a : J → Bool → Fin 3 → V →ₗ[ZMod 2] ZMod 2)
    (offers : I → Finset J) (width : ∀ i, (offers i).card ≤ t) (w : V → I)
    (available : ∀ v, ∏ j ∈ offers (w v), edgeBit a j v = 1)
    (first : ∀ i v, i < w v → ∏ j ∈ offers i, edgeBit a j v = 0) :
    ∃ K : Finset I, K.card ≤ 2^(16*(6*t+b+1)) ∧
        (∑ i ∈ Kᶜ, winMass w i) ≤ 1 / 2^b := by
  refine prune_low_degree b w (fun i v => ∏ j ∈ offers i, edgeBit a j v)
    available first ?_
  intro d i
  exact (LowDegree.prod (offers i) (fun j x => edgeBit a j (affineEval d x))
     (fun j _ => degree_edge a j d)).mono (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 6 (width i))

#print axioms prune_cover
#print axioms prune_low_degree
#print axioms prune_affine

end
end SharpSpan
