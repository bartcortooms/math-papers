import QFeatureTarget

/-! Bound all feature sizes by powers of two. At the common level d=L
the row exponent can be exponential in L, since the total number of rows
is also only exponential in L. Elsewhere the exponent is linear in d. -/
namespace Chow.Q
noncomputable section
open Finset
namespace BudgetProof
variable {L m s d : ℕ}

private lemma cost_ge (L : ℕ) : L ≤ cost L :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private lemma lower (hL : 1000 ≤ L) (s : ℕ) : 2^(100000*L) ≤ level L s := by
  have hc : 0 < cost L := (show 0 < L by omega).trans_le (cost_ge L)
  exact Nat.le_mul_of_pos_right _ (by positivity : 0 < (2^60 * cost L)^s)

private lemma upper (hL : 1000 ≤ L) (hs : s ≤ L) :
    16 * level L s ≤ 2^(200000 * cost L) := by
  let q := Nat.log 2 L + 1
  have hq : 1 ≤ q := Nat.succ_pos _
  have hl : L ≤ 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hc : cost L ≤ 2^q * 2^q := Nat.mul_le_mul hl (Nat.lt_two_pow_self (n := q)).le
  have he : 4 + (100000*L + (60+(q+q))*s) ≤ 200000 * cost L := by
    change 4 + (100000*L + (60+(q+q))*s) ≤ 200000 * (L*q)
    nlinarith only [hL,hs,Nat.mul_le_mul_left q hs,Nat.mul_le_mul_left L hq]
  calc
    _ ≤ 2^4 * (2^(100000*L) * (2^60 * (2^q * 2^q))^s) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) _))
    _ = 2^(4 + (100000*L + (60+(q+q))*s)) := by
      rw [← pow_add (2:ℕ) q q, ← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

private lemma plus_one (hL : 1000 ≤ L) (hm : m ≤ 2^(800*L)) :
    m+1 ≤ 2^(801*L) := by
  refine le_trans (b := 2^(800*L+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  have h : 0 < (2:ℕ)^(800*L) := by positivity
  omega

private lemma common (hL : 1000 ≤ L) (hm : m+1 ≤ 2^(801*L)) :
    L + m + 1 ≤ 2^(802*L) := by
  have hl : L ≤ 2^(801*L) := (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans (b := 2^(801*L+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega

private lemma to_real {a b : ℕ} (h : a ≤ 2^b) : (a:ℝ) ≤ 2^b := by exact_mod_cast h

private lemma row_exp {p q : ℕ} (hp : coeffParam L m d ≤ 2^p) (hd : d ≤ 2^q) :
    rowCost L m d ≤ (2:ℝ)^(p*(10000 * coeffParam L m d)*(2*d) + q*(10000*d)) := by
  rw [rowCost,radius,pow_add,pow_mul (2:ℝ) _ (2*d),pow_mul (2:ℝ) p,pow_mul (2:ℝ) q]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (to_real hp) _) _)
    (pow_le_pow_left₀ (by positivity) (to_real hd) _) (by positivity) (by positivity)

private def charge (L d : ℕ) := 2^(3000*L) + 3000000000 * cost L * d

private lemma common_charge (a d L : ℕ) (hL : 1000 ≤ L) (ha : a ≤ 2^(802*L))
    (hd : d ≤ a) :
    a * (10000*a) * (2*d) + a * (10000*d) ≤ 2^(3000*L) := by
  have hd' := hd.trans ha
  have h1 : 1 ≤ 2^(802*L) := Nat.succ_le_of_lt (by positivity)
  have he : a * (10000*a) * (2*d) + a * (10000*d) ≤
      30000 * (2^(802*L))^3 := by
    have hu := Nat.mul_le_mul (Nat.mul_le_mul ha ha) hd'
    have hv := Nat.mul_le_mul (Nat.mul_le_mul ha hd') h1
    linarith only [hu,hv]
  refine he.trans ?_
  calc
    _ ≤ 2^15 * (2^(802*L))^3 := Nat.mul_le_mul_right _ (by decide : 30000 ≤ 2^15)
    _ = 2^(15+802*L*3) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma row (hL : 1000 ≤ L) (hm : m+1 ≤ 2^(801*L)) (hd : d ≤ 2^(200000 * cost L)) :
    rowCost L m d ≤ (2:ℝ)^(charge L d) := by
  by_cases h : d = L
  · subst d
    let a := coeffParam L m L
    have he : a = L + m + 1 := if_pos rfl
    have hla : L ≤ a := by rw [he]; omega
    have hpa : a ≤ 2^a := (Nat.lt_two_pow_self (n := a)).le
    refine le_trans (row_exp (L := L) (m := m) (d := L) hpa (hla.trans hpa))
      (pow_le_pow_right₀ (by norm_num) ?_)
    exact (common_charge a L L hL (by rw [he]; exact common hL hm) hla).trans
      (Nat.le_add_right _ _)
  · have hp : coeffParam L m d ≤ 2^(Nat.log 2 L+1) := by
      rw [coeffParam,if_neg h]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
    refine le_trans (row_exp hp hd) (pow_le_pow_right₀ (by norm_num) ?_)
    rw [coeffParam,if_neg h]
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold cost
    linarith only [Nat.zero_le (L * (Nat.log 2 L + 1) * d)]

variable {σ : Type} [Fintype σ]

private lemma total (D : σ → ℕ) (hL : 1000 ≤ L) (hσ : Fintype.card σ ≤ 2^(801*L))
    (ht : (∑ i, D i) ≤ 4 * level L s) :
    (∑ i, charge L (D i)) ≤ allowance L s := by
  have hbase : Fintype.card σ * 2^(3000*L) ≤ level L s := by
    refine le_trans (Nat.mul_le_mul_right _ hσ) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (lower hL s)
  have hc : 1 ≤ cost L := (show 1 ≤ L by omega).trans (cost_ge L)
  simp only [charge,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,allowance]
  linarith only [hbase,Nat.mul_le_mul_left (cost L) ht,
    Nat.mul_le_mul_right (level L s) hc, Nat.zero_le (cost L * level L s)]

private lemma count (D n : σ → ℕ) (hL : 1000 ≤ L) (hs : s ≤ L)
    (hm : m+1 ≤ 2^(801*L)) (ht : (∑ i, D i) ≤ 4 * level L s)
    (hn : ∀ i, n i ≤ 2*D i) :
    let N := (m+1)*(m+1) + ∑ i, n i
    ((N:ℝ)+1)^N ≤ room L s := by
  intro N
  have hsq : (m+1)*(m+1) ≤ level L s := by
    refine le_trans (Nat.mul_le_mul hm hm) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (lower hL s)
  have hsum := sum_le_sum (s := univ) (fun i _ => hn i)
  rw [← mul_sum] at hsum
  have hn' : N ≤ 9 * level L s := by unfold N; omega
  have hb : (N:ℝ)+1 ≤ 2^(200000*cost L) := by
    have hpos : 0 < level L s := lt_of_lt_of_le (by positivity) (lower hL s)
    have h' : N+1 ≤ 2^(200000*cost L) := (show N+1 ≤ 16 * level L s by omega).trans
      (upper hL hs)
    exact_mod_cast h'
  refine le_trans (pow_le_pow_left₀ (by positivity) hb N) ?_
  rw [← pow_mul,room,allowance]
  apply pow_le_pow_right₀ (by norm_num)
  linarith only [Nat.mul_le_mul_left (cost L) hn', Nat.zero_le (cost L * level L s)]

end BudgetProof

open BudgetProof in
theorem budget : Budget := by
  intro σ _ L m s D n hL hs hm hσ _ ht hn
  have hm' := plus_one hL hm
  have hc := total D hL (hσ.trans hm') ht
  have row_bound (i : σ) : rowCost L m (D i) ≤ (2:ℝ)^(charge L (D i)) := by
    have hd := (single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht
    exact row hL hm' (le_trans (show D i ≤ 16 * level L s by omega) (upper hL hs))
  have ha : 1000*L ≤ allowance L s := by
    have hpos : 0 < level L s := lt_of_lt_of_le (by positivity) (lower hL s)
    unfold allowance
    exact (show 1000*L ≤ 2^45 * cost L by have := cost_ge L; omega).trans
      (Nat.le_mul_of_pos_right _ hpos)
  have hr : (2:ℝ)^(1000*L) ≤ room L s := pow_le_pow_right₀ (by norm_num) ha
  refine ⟨count D n hL hs hm' ht hn,?_,?_,hr,?_,?_⟩
  · refine le_trans (prod_le_prod (fun i _ => ?_) (fun i _ => row_bound i)) ?_
    · unfold rowCost radius
      positivity
    · rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by norm_num) hc
  · intro i
    have hi := (single_le_sum (f := fun j => charge L (D j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc
    exact (row_bound i).trans (pow_le_pow_right₀ (by norm_num) hi)
  · refine le_trans ?_ hr
    exact_mod_cast (hm'.trans (Nat.pow_le_pow_right (by decide) (by omega : 801*L ≤ 1000*L)))
  · refine le_trans ?_ hr
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms budget
end
end Chow.Q
