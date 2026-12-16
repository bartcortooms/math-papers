import ExpectedSpan
import JointSpan
import QuestionOne

/-! Translate the public statements to the independently developed proofs. -/
namespace SpanCheck
noncomputable section
open SharpSpan SharpSpan.Separation SharpSpan.Dyadic Finset Matrix
open scoped Classical

variable {N k d : ℕ}

private theorem toLocal {p : Score N} {q : ℝ} (law : independent p q k) :
    LocalProduct p bit q k := by
  intro s hs u
  let a i := u i true - u i false
  let b i := u i false
  let one (i : Fin N) (x : Finset (Fin N)) : ℝ := if i ∈ x then 1 else 0
  have step (i : Fin N) (x : Finset (Fin N)) :
      u i (bit i x) = a i * one i x + b i := by
    by_cases h : i ∈ x <;> simp [bit,h,a,b,one]
  have allOn (t x : Finset (Fin N)) :
      ∏ i ∈ t, one i x = if t ⊆ x then 1 else 0 := by
    split
    next sub => exact prod_eq_one fun i hi => if_pos (sub hi)
    next ns =>
      obtain ⟨i,hi,hx⟩ := not_subset.mp ns
      exact prod_eq_zero hi (if_neg hx)
  have rhs (i : Fin N) : (1-q)*u i false + q*u i true = a i * q + b i := by
    unfold a b
    ring
  simp_rw [step,rhs]
  simp only [prod_add, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have lt := law t ((card_le_card (mem_powerset.mp ht)).trans hs)
  rw [prod_mul_distrib, prod_const, ← lt, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,allOn]
  split <;> ring

theorem hittingResult : Hitting := by
  intro n w q δ r A μ p hw hq hq' hd hd' width pos total size law hp ind
  have res := SharpSpan.hitting (A := A) (r := r) ⟨μ,pos,total,law⟩ p bit
    hp hq hq' hd hd' hw width size (toLocal ind)
  have eq (x : Finset (Fin n)) : hit A bit x ↔ ∃ a ∈ A, a ⊆ x := by
    simp [hit, bit, Finset.subset_iff]
  simpa only [eq] using res

theorem sunflowerResult : QuestionOne := by
  intro n w q δ A p hw hq hq' hd hd' width two large hp ind
  obtain ⟨D,sub,C,two',core,miss⟩ := SharpSpan.question_one p bit hp hq hq' hd hd'
    hw width two large (toLocal ind)
  refine ⟨D,sub,C,two',core,?_⟩
  have eq (x : Finset (Fin n)) : hit D (forced C bit) x ↔ ∃ a ∈ D, a \ C ⊆ x := by
    constructor
    · rintro ⟨a,ha,yes⟩
      refine ⟨a,ha,fun i hi => ?_⟩
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simpa [forced,v,bit] using yes i u
    · rintro ⟨a,ha,sub'⟩
      refine ⟨a,ha,fun i hi => ?_⟩
      by_cases h : i ∈ C
      · simp [forced,h]
      · simp [forced,h,bit,sub' (mem_sdiff.mpr ⟨hi,h⟩)]
  simpa only [eq] using miss

private theorem trace16 {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sn 3 X ^ 16 = ((X * Xᵀ)^8).trace := by
  change sn 3 X ^ (2^(3+1)) = _
  rw [powers]
  have rep (M : Matrix (Fin m) (Fin m) ℝ) : M^8 = ((M*M)*(M*M))*((M*M)*(M*M)) := by
    simp only [show (8:ℕ) = 2*2*2 from rfl, pow_mul, sq]
  rw [rep]
  rfl

theorem comparisonResult : Comparison := by
  intro m n a b X
  have transfer (Y : Matrix (Fin m) (Fin n) ℝ) (le : sn 3 Y ≤ 8*sn 3 X) :
      ((Y * Yᵀ)^8).trace ≤ 8^16 * ((X * Xᵀ)^8).trace := by
    rw [← trace16, ← trace16, ← mul_pow]
    exact pow_le_pow_left₀ (nn _ _) le _
  have both := comparison16 a b X
  exact ⟨transfer _ both.1,transfer _ both.2⟩

private theorem source {f : Score N} (h : input f) : f ∈ inputs (Fin N) := by
  rcases h with ⟨i,hi⟩|⟨c,hc⟩
  · exact Or.inr ⟨i,funext hi⟩
  · exact Or.inl ⟨c,funext hc⟩

private theorem readTree (T : Tree N) : ∃ d, Form T.leaves d T.score := by
  induction T with
  | constant c => exact ⟨0,.source (.inl ⟨c,rfl⟩)⟩
  | bit i => exact ⟨0,.source (.inr ⟨i,rfl⟩)⟩
  | branch op ok _ _ ihl ihr =>
    obtain ⟨_,l⟩ := ihl
    obtain ⟨_,r⟩ := ihr
    exact ⟨_,.join l r op ok⟩

private def smallDepth (d : ℕ) (f : Score N) := ∃ s e, e ≤ d ∧ Form s e f

/-- Adding a gate retains every previously computed signal. The induction
also bounds the unfolded depth, with no bound on the unfolded size. -/
private theorem translate {f : Score N} (c : Circuit N k d f) :
    Computes 2 k f ∧ smallDepth d f := by
  obtain ⟨G,time,steps,last⟩ := c
  have prefixBuilt (n : ℕ) (hn : n ≤ k) :
      ∃ F, Built 2 n F ∧ ∀ l g, wire G time n l g → g ∈ F ∧ smallDepth l g := by
    induction n with
    | zero =>
      refine ⟨_,.start,?_⟩
      rintro l g (hi | ⟨j,hj,_⟩)
      · exact ⟨source hi,1,0,Nat.zero_le _,.source (source hi)⟩
      · omega
    | succ n ih =>
      let i : Fin k := ⟨n,hn⟩
      obtain ⟨F,prev,ok⟩ := ih (by omega)
      obtain ⟨pos,a,b,op,mon,ha,hb,formula⟩ := steps i
      obtain ⟨af,sa,da,la,ta⟩ := ok _ _ ha
      obtain ⟨bf,sb,db,lb,tb⟩ := ok _ _ hb
      let u : Fin 2 → Score N := fun j => if j = 0 then a else b
      let φ : (Fin 2 → ℝ) → ℝ := fun x => op (x 0) (x 1)
      have good (j) : u j ∈ F := by unfold u; split <;> assumption
      have inc : Monotone φ := fun _ _ h => mon _ _ _ _ (h 0) (h 1)
      have eq : G i = gate φ u := by funext x; simpa [gate,φ,u] using formula x
      have next := Built.step prev u good φ inc
      rw [← eq] at next
      refine ⟨_,next,?_⟩
      intro l g read
      by_cases h : wire G time n l g
      · exact ⟨Set.mem_insert_of_mem _ (ok l g h).1,(ok l g h).2⟩
      rcases read with hi | ⟨j,hj,tj,rfl⟩
      · exact (h (.inl hi)).elim
      have lower : n ≤ j.val := le_of_not_gt fun lt => h (.inr ⟨j,lt,tj,rfl⟩)
      have ji : j = i := Fin.ext (by change j.val = n; omega)
      subst j
      refine ⟨Set.mem_insert _ _,sa+sb,max da db + 1,by omega,?_⟩
      rw [funext formula]
      exact .join ta tb op mon
  obtain ⟨F,built,ok⟩ := prefixBuilt k le_rfl
  exact ⟨⟨F,built,(ok _ _ last).1⟩,(ok _ _ last).2⟩

private theorem transferFormula {f : Score N} (h : Difficult (rounds N) f) :
    FormulaBounds f := by
  obtain ⟨p,q,hp,hq,gap⟩ := h
  refine ⟨p,q,hp,hq,?_⟩
  rintro g z (⟨k,c⟩ | ⟨T,small,rfl⟩)
  · obtain ⟨s,e,le,tr⟩ := (translate c).2
    exact gap s e g z tr (.inl le)
  · obtain ⟨e,tr⟩ := readTree T
    exact gap _ _ _ z tr (.inr small)

private theorem transferExact {f : Score N} (large : 2^25 ≤ N) (h : Difficult (rounds N) f) :
    ExactBounds f := by
  obtain ⟨ht,_,upper⟩ := rounds_bounds large
  constructor
  · intro n depth g z c correct
    obtain ⟨s,e,le,tr⟩ := (translate c).2
    have low := (h.exact ht z tr correct).1
    omega
  · intro T z correct
    obtain ⟨e,tr⟩ := readTree T
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (show N/2^26 ≤ rounds N / 16 by omega)) (h.exact ht z tr correct).2

/-- No code hypothesis. These are the specified columns, including padding. -/
theorem specified (N : ℕ) (large : 2^59 ≤ N) :
    AtMatrix (Joint.columns N) (Joint.target N) := by
  obtain ⟨rows,_,nz,bound,⟨p,q,hp,hq,power⟩,formula⟩ := Joint.combined large
  refine ⟨rows,nz,transferFormula formula,transferExact (by omega) formula,
    fun n _ c => bound n (translate c).1,
    p,q,hp,hq,?_⟩
  intro n d g z c small
  exact power n g z (translate c).1 small

theorem combinedResult : Combined :=
  fun N large => ⟨_,_,_,_,specified N large⟩

theorem formulaResult (N : ℕ) (large : 2^25 ≤ N) :
    FormulaBounds (predicate (Joint.columns N) (Joint.target N)) ∧
    ExactBounds (predicate (Joint.columns N) (Joint.target N)) :=
  ⟨transferFormula (Joint.formula large), transferExact large (Joint.formula large)⟩

#print axioms hittingResult
#print axioms sunflowerResult
#print axioms comparisonResult
#print axioms specified
#print axioms combinedResult
#print axioms formulaResult
end
end SpanCheck
