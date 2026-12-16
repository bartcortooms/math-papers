import BinaryTower

/-! A deterministic inner binary code. At each step take the first
binary row that removes at least one quarter of the surviving pairs.
Start with all ordered pairs. At the first step, pairs containing zero
are discarded automatically. Only the smallest alphabet is searched. -/
namespace SharpSpan.Encoder
open Finset

abbrev Pairs (b : ℕ) := Finset (Bits b × Bits b)
variable {b : ℕ}

def dot (r x : Bits b) : ZMod 2 := ∑ i, r i * x i

theorem dot_add (r x y : Bits b) : dot r (x+y) = dot r x + dot r y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

def onBit (u : ZMod 2) : ℕ := if u = 0 then 0 else 1

private theorem half {x : Bits b} (hx : x ≠ 0) :
    2 * ∑ r : Bits b, onBit (dot r x) = Fintype.card (Bits b) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; exact hx (funext fun i => by_contra fun neq => h ⟨i,neq⟩)
  have one : x i = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hi
  let e := Equiv.addRight (Pi.single i 1 : Bits b)
  have toggle (r : Bits b) : dot (e r) x = dot r x + 1 := by
    change dot (r + Pi.single i 1) x = _
    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single i]
    · simp [one]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have move : (∑ r, onBit (dot (e r) x)) = ∑ r, onBit (dot r x) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [two_mul]
  nth_rw 1 [← move]
  rw [← sum_add_distrib]
  have flip : ∀ z : ZMod 2, onBit (z+1) + onBit z = 1 := by decide
  simp [toggle, flip]

def missed (r : Bits b) (p : Bits b × Bits b) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (dot r p.1 = 0 ∨ dot r p.2 = 0)

instance (r : Bits b) (p : Bits b × Bits b) : Decidable (missed r p) := by
  unfold missed
  infer_instance

private theorem single (p : Bits b × Bits b) :
    4 * (∑ r : Bits b, if missed r p then 1 else 0 : ℕ) ≤ 3 * Fintype.card (Bits b) := by
  by_cases hx : p.1 = 0
  · simp [missed,hx]
  by_cases hy : p.2 = 0
  · simp [missed,hy]
  have id : ∀ a c : ZMod 2,
      2 * (if a = 0 ∨ c = 0 then 1 else 0) + (onBit a + onBit c) =
      2 + onBit (a+c) := by decide
  have eq := sum_congr (s₁ := (univ : Finset (Bits b))) rfl
    (fun r _ => id (dot r p.1) (dot r p.2))
  simp only [← dot_add, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at eq
  have last : 2 * ∑ r : Bits b, onBit (dot r (p.1+p.2)) ≤ Fintype.card (Bits b) := by
    by_cases hz : p.1+p.2 = 0
    · rw [hz]; simp [dot,onBit]
    exact (half hz).le
  have := half hx
  have := half hy
  simp only [missed,hx,hy,ne_eq,not_false_eq_true,true_and]
  omega

def remain (S : Pairs b) (r : Bits b) : Pairs b := S.filter (missed r)

theorem greedy_step (S : Pairs b) : ∃ r : Bits b, 4 * #(remain S r) ≤ 3 * #S := by
  by_contra! h
  have cost : (∑ r : Bits b, 3 * #S) < ∑ r : Bits b, 4 * #(remain S r) :=
    sum_lt_sum_of_nonempty univ_nonempty fun r _ => h r
  have bound := sum_le_sum (s := S) (fun p _ => single p)
  have count (r : Bits b) : #(remain S r) = ∑ p ∈ S, if missed r p then 1 else 0 := by
    simp [remain]
  simp only [count, ← mul_sum] at cost
  rw [sum_comm] at cost
  simp only [← mul_sum, sum_const, smul_eq_mul] at bound
  simp only [sum_const, card_univ, smul_eq_mul] at cost
  exact cost.not_ge (bound.trans_eq (by ring))

def eligible (S : Pairs b) : Finset (Fin (2^b)) :=
  univ.filter fun i => 4 * #(remain S ((number b).symm i)) ≤ 3 * #S

theorem eligible_ne (S : Pairs b) : (eligible S).Nonempty := by
  obtain ⟨r,h⟩ := greedy_step S
  exact ⟨number b r, by simpa [eligible] using h⟩

def pick (S : Pairs b) : Bits b :=
  (number b).symm ((eligible S).min' (eligible_ne S))

theorem pick_le (S : Pairs b) : 4 * #(remain S (pick S)) ≤ 3 * #S :=
  (mem_filter.mp ((eligible S).min'_mem (eligible_ne S))).2

def survivors (b : ℕ) : ℕ → Pairs b
  | 0 => univ
  | i+1 => let S := survivors b i; remain S (pick S)

def lastBlock (b : ℕ) (x : Bits b) : Bits (8*b) :=
  fun i => dot (pick (survivors b i.val)) x

theorem volume (b i : ℕ) :
    4^i * #(survivors b i) ≤ 3^i * 4^b := by
  induction i with
  | zero =>
    simp [survivors,ZMod.card,← mul_pow]
  | succ i ih =>
    rw [pow_succ,pow_succ, mul_assoc]
    refine (Nat.mul_le_mul_left _ (pick_le (survivors b i))).trans ?_
    have := Nat.mul_le_mul_left 3 ih
    simpa only [mul_assoc,mul_left_comm,mul_comm] using this

theorem last_common (hb : 0 < b) (x : Bits b) (hx : x ≠ 0) (y : Bits b) (hy : y ≠ 0) :
    ∃ i, lastBlock b x i ≠ 0 ∧ lastBlock b y i ≠ 0 := by
  by_contra no
  have mem (i : ℕ) (hi : i ≤ 8*b) : (x,y) ∈ survivors b i := by
    induction i with
    | zero => simp [survivors]
    | succ i ih =>
      apply mem_filter.mpr
      refine ⟨ih (by omega),hx,hy,?_⟩
      by_contra! yes
      exact no ⟨⟨i,hi⟩,yes⟩
  have h := (Nat.le_mul_of_pos_right (4^(8*b))
    (card_pos.mpr ⟨_,mem _ le_rfl⟩)).trans (volume b (8*b))
  rw [pow_mul,pow_mul,← mul_pow] at h
  exact (pow_lt_pow_left₀ (by decide : 3^8*4 < (4:ℕ)^8) (by decide) hb.ne').not_ge h

#print axioms last_common
end SharpSpan.Encoder
