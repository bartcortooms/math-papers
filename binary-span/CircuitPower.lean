import Separation

/-! A one-sided fourth-power inequality. Keep the mass estimate on the
chosen core rather than forcing the core to be empty at the output. -/
namespace SharpSpan.Separation
open Finset
open scoped Classical
noncomputable section

variable {α Ω V : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype V]
variable {A L n : ℕ}

private theorem budget (ha : 1 ≤ A) (hl : 256*A ≤ L) (hn : n ≤ 2^A) :
    let γ := (1:ℝ)/2^A / 32
    let ε := (1:ℝ)/2^(2*A+5)
    let M := (2^(16*(4*A+(2*A+5)+1)) : ℕ)
    (n:ℝ)*(1/16:ℝ)^(4*A+1) ≤ γ ∧ (1/16:ℝ)^(4*A+1) ≤ γ ∧
    (n:ℝ) * (ε+ M*(1/2^L)) ≤ 2*γ ∧ (1:ℝ)/2^L ≤ γ := by
  intro γ ε M
  have eg : ε ≤ γ := by
    unfold γ ε
    rw [div_div,show (32:ℝ) = 2^5 by norm_num,← pow_add]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have cost : (n:ℝ)*ε ≤ γ := by
    unfold γ ε
    rw [mul_one_div,div_div,show (32:ℝ) = 2^5 by norm_num,← pow_add,
      show 2*A+5 = A+(A+5) by omega,pow_add,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  have dec : (1/16:ℝ)^(4*A+1) ≤ ε := by
    unfold ε
    rw [div_pow,one_pow,show (16:ℝ) = 2^4 by norm_num,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have small : (M:ℝ)*(1/2^L) ≤ ε := by
    unfold M ε
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨(mul_le_mul_of_nonneg_left dec (Nat.cast_nonneg n)).trans cost,
    dec.trans eg,?_,le_trans ?_ eg⟩
  · rw [mul_add,two_mul]
    exact add_le_add cost ((mul_le_mul_of_nonneg_left small (Nat.cast_nonneg n)).trans cost)
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem fourth {x y c : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hc : 0 ≤ c) (h : x ≤ y+c) : x^4 ≤ y^4 + 4*c := by
  have aux (i : ℕ) : x^i ≤ y^i + (i:ℝ)*c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ]
      have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg hx i)
      have h2 := mul_le_mul_of_nonneg_right ih hy
      have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx1 (n := i)) hc
      have h4 := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (i:ℝ)*c by positivity)
      linarith only [h1,h2,h3,h4]
  simpa using aux 4

private theorem cylinder (B : α → V → Bool)
    (indB : LocalProduct (uniformWeight V) B (1/2) (2*L))
    (C : Finset α) (hc : C.card ≤ 2*L) :
    mass (uniformWeight V) (contain univ (marked B) C) = (1/2:ℝ)^C.card := by
  classical
  let f := fun (_ : α) (b : Bool) => if b then (1:ℝ) else 0
  have point (v : V) : (∏ i ∈ C, f i (B i v)) = if C ⊆ marked B v then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun i hi => by simp [f,mem_marked.mp (h hi)]
    · rename_i h
      obtain ⟨i,hi,no⟩ := not_subset.mp h
      exact prod_eq_zero hi (by simp [f,mt mem_marked.mpr no])
  have law := indB C hc f
  simp only [point,mul_ite,mul_zero,mul_one,← sum_filter] at law
  simpa [f,mass,contain] using law

theorem affine_power [AddCommGroup V] [Module (ZMod 2) V]
    (ha : 1 ≤ A) (hl : 256*A ≤ L) (hn : n ≤ 2^A)
    {p : Ω → ℝ} {X : Ω → Finset α} (hp : ∀ x, 0 ≤ p x)
    (spread : SpreadThrough p X (2^26*(L:ℝ)) (2*(4*A)))
    (B : α → V → Bool) (a : α → V →ₗ[ZMod 2] ZMod 2) (c : α → ZMod 2)
    (affine : ∀ i v, B i v = decide (a i v + c i = 1))
    (indB : LocalProduct (uniformWeight V) B (1/2) (2*L))
    {f : Signal α} (circuit : Computes 2 n f) (z : ℝ) :
    mass p (univ.filter fun x => z ≤ f (X x)) ≤
      (mass (uniformWeight V) (univ.filter fun v => z ≤ f (marked B v)))^4 + 1/2^A := by
  let γ := (1:ℝ)/2^A / 32
  have eg : 0 < γ := by unfold γ; positivity
  have hl' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hits := fair_hits (by omega : 256 ≤ L) (by omega : 32*(2*(4*A)) ≤ L) B indB
  have cap := capture_affine B a c affine (4*A) (2*A+5)
  rw [show (2:ℝ)^26*L = 16*(2^22*(L:ℝ)) by ring] at spread
  obtain ⟨first,tiny,second,last⟩ := budget ha hl hn
  obtain ⟨_,built,hf⟩ := circuit
  obtain ⟨D,E,hd,he,approxs⟩ := approximate hp weightPos (by positivity) spread hits cap
    (by positivity) (by omega) le_rfl built
  obtain ⟨g,hg,lo,hi⟩ := approxs f hf
  let U := univ.filter fun x => z ≤ g (X x)
  let W := univ.filter fun v => z ≤ f (marked B v)
  let q := uniformWeight V
  have cost : mass p (univ.filter fun x => z ≤ f (X x)) ≤ γ + mass p U := by
    refine le_trans (mass_mono hp ?_) ((mass_union hp D U).trans
      (add_le_add (hd.trans first) le_rfl))
    exact fun x hx => mem_union.mpr (or_iff_not_imp_left.mpr fun out =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (lo x out)⟩)
  change _ ≤ (mass q W)^4 + 1/2^A
  have total : mass q W ≤ 1 := (mass_mono weightPos (subset_univ W)).trans_eq weightTotal
  have pos := mass_nonneg (p := q) weightPos W
  by_cases small : mass p U ≤ (1/16:ℝ)^(4*A+1)
  · have h : mass p U ≤ γ := small.trans tiny
    have := pow_nonneg pos 4
    unfold γ at *
    linarith
  obtain ⟨C,cw,pay,x,hx,_,safe⟩ := trigger hp weightPos (by positivity) spread hits
    (hg.weaken (by omega)) U (lt_of_not_ge small)
  let R := univ.filter fun v => C ⊆ marked B v ∧ g (marked B v) < g (X x)
  have bound : (1/2:ℝ)^C.card ≤ mass q W + 3*γ := by
    rw [← cylinder B indB C (by omega)]
    have cover : contain univ (marked B) C ⊆ W ∪ (E ∪ R) := by
      intro v hv
      apply mem_union.mpr
      apply or_iff_not_imp_right.mpr
      intro hn
      have ge : g (X x) ≤ g (marked B v) := le_of_not_gt fun h =>
        hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,h⟩))
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans
        (ge.trans (hi v fun h => hn (mem_union_left _ h)))⟩
    refine (mass_mono weightPos cover).trans ((mass_union weightPos _ _).trans
      (add_le_add le_rfl ((mass_union weightPos _ _).trans ?_)))
    have hh : mass q E ≤ 2*γ := he.trans second
    have rr : mass q R ≤ γ := safe.trans last
    change mass q E + mass q R ≤ _
    linarith only [hh,rr]
  have strong := fourth (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    pos total (by positivity) bound
  rw [← pow_mul,mul_comm,pow_mul,show (1/2:ℝ)^4 = 1/16 by norm_num] at strong
  unfold γ at cost strong eg
  linarith only [cost,pay,strong,eg]

#print axioms affine_power
end
end SharpSpan.Separation
