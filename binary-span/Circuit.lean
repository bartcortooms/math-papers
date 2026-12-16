import GatePruning
/-!
Semantic straight-line circuits. Each extension adds a single gate. Inputs,
constants and all earlier signals stay available, with arbitrary fan-out.
-/
namespace SharpSpan.Separation
open Finset
noncomputable section
open scoped Classical

variable {α Ω V : Type} [DecidableEq α] {t w k n : ℕ}

abbrev Signal (α : Type) := Finset α → ℝ

def inputs (α : Type) [DecidableEq α] : Set (Signal α) :=
  {f | (∃ c, f = fun _ => c) ∨ ∃ i : α, f = fun x => if i ∈ x then 1 else 0}

def gate (φ : (Fin k → ℝ) → ℝ) (u : Fin k → Signal α) : Signal α :=
  fun x => φ (fun i => u i x)

inductive Built (k : ℕ) : ℕ → Set (Signal α) → Prop
  | start : Built k 0 (inputs α)
  | step {n F} (prev : Built k n F) (u : Fin k → Signal α) (avail : ∀ i, u i ∈ F)
      (φ : (Fin k → ℝ) → ℝ) (mono : Monotone φ) :
      Built k (n+1) (insert (gate φ u) F)

def Computes (k n : ℕ) (f : Signal α) := ∃ F, Built k n F ∧ f ∈ F

omit [DecidableEq α] in
theorem Short.weaken {f : Signal α} (hf : Short t f) (h : t ≤ w) : Short w f := by
  refine ⟨hf.1,fun x => ?_⟩
  obtain ⟨T,sub,sz,val⟩ := hf.2 x
  exact ⟨T,sub,sz.trans h,val⟩

theorem input_short (ht : 1 ≤ t) {f : Signal α} (hf : f ∈ inputs α) : Short t f := by
  rcases hf with ⟨c,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨fun _ _ _ => le_rfl,fun _ => ⟨∅,empty_subset _,by simp,rfl⟩⟩
  refine ⟨?_,?_⟩
  · intro x y le
    by_cases h : i ∈ x
    · simp [h,show i ∈ y from le h]
    · simp [h]; split <;> norm_num
  · intro x
    by_cases h : i ∈ x
    · exact ⟨{i},singleton_subset_iff.mpr h,by simpa using ht,by simp [h]⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩

theorem gate_short {φ : (Fin k → ℝ) → ℝ} (hm : Monotone φ)
    {u : Fin k → Signal α} (hu : ∀ i, Short t (u i)) :
    Short (k*t) (gate φ u) := by
  refine ⟨fun _ _ le => hm (fun i => (hu i).1 le),?_⟩
  intro x
  choose T sub size val using (fun i => (hu i).2 x)
  have incl : univ.biUnion T ⊆ x := biUnion_subset.mpr fun i _ => sub i
  refine ⟨univ.biUnion T,incl,?_,congrArg φ (funext fun i => ?_)⟩
  · apply card_biUnion_le.trans
    exact (sum_le_sum (s := univ) (fun i _ => size i)).trans (by simp)
  · refine le_antisymm ((hu i).1 incl) ?_
    rw [← val i]
    exact (hu i).1 (subset_biUnion_of_mem T (mem_univ i))

variable [Fintype α] [Fintype Ω] [Fintype V]
variable {p : Ω → ℝ} {q : V → ℝ} {X : Ω → Finset α} {Y : V → Finset α}
variable {r δ ε : ℝ} {M : ℕ}

/-- Two exceptional sets work simultaneously for all available signals. -/
theorem approximate (hp : ∀ x, 0 ≤ p x) (hq : ∀ v, 0 ≤ q v) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w) (hits : Hits q Y w r δ)
    (capture : Captures Y q t M ε) (d0 : 0 ≤ δ) (ht : 1 ≤ t) (kw : k*t ≤ w)
    {F : Set (Signal α)} (built : Built k n F) :
    ∃ (D : Finset Ω) (E : Finset V),
      mass p D ≤ (n:ℝ) * (1/16:ℝ)^(t+1) ∧ mass q E ≤ (n:ℝ) * (ε+ M*δ) ∧
      ∀ f ∈ F, ∃ g, Short t g ∧ (∀ x, x ∉ D → f (X x) ≤ g (X x)) ∧
        (∀ v, v ∉ E → g (Y v) ≤ f (Y v)) := by
  induction built with
  | start =>
    exact ⟨∅,∅,by simp [mass],by simp [mass],fun f hf =>
      ⟨f,input_short ht hf,fun _ _ => le_rfl,fun _ _ => le_rfl⟩⟩
  | @step n F prev u hu φ hm ih =>
    obtain ⟨D,E,hd,he,all⟩ := ih
    choose g hg low high using (fun i => all (u i) (hu i))
    let H := gate φ g
    have raw : Short w H := (gate_short hm hg).weaken kw
    obtain ⟨G,short,safe,loss⟩ := compress hp hq r0 spread hits d0 raw t
    have gain := increase hq d0 capture short safe
    let D' := univ.filter fun x => G (X x) < H (X x)
    let E' := univ.filter fun v => H (Y v) < G (Y v)
    refine ⟨D ∪ D',E ∪ E',?_,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (mass_union hp D D').trans (add_le_add hd loss)
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (mass_union hq E E').trans (add_le_add he gain)
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | old
    · refine ⟨G,short,?_,?_⟩
      · intro x hx
        have h : gate φ u (X x) ≤ H (X x) :=
          hm (fun i => low i x (fun a => hx (mem_union_left _ a)))
        exact h.trans (le_of_not_gt fun a =>
          hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)))
      · intro v hv
        have h : H (Y v) ≤ gate φ u (Y v) :=
          hm (fun i => high i v (fun a => hv (mem_union_left _ a)))
        exact le_trans (le_of_not_gt fun a =>
          hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩))) h
    · obtain ⟨a,ha,lo,hi⟩ := all f old
      exact ⟨a,ha,fun x hx => lo x (fun h => hx (mem_union_left _ h)),
        fun v hv => hi v (fun h => hv (mem_union_left _ h))⟩

private theorem cover_total (hp : ∀ x, 0 ≤ p x) (one : mass p univ = 1)
    (A B : Finset Ω) (h : ∀ x, 0 < p x → x ∈ A ∨ x ∈ B) :
    1 ≤ mass p A + mass p B := by
  have he : mass p (A ∪ B) = mass p univ := by
    refine sum_subset (subset_univ _) ?_
    intro x _ no
    exact le_antisymm (le_of_not_gt fun pos => no (mem_union.mpr (h x pos))) (hp x)
  exact (he.trans one).symm.le.trans (mass_union hp _ _)

theorem separate (hp : ∀ x, 0 ≤ p x) (hq : ∀ v, 0 ≤ q v)
    (pone : mass p univ = 1) (qone : mass q univ = 1) (r0 : 0 < r)
    (spread : SpreadThrough p X (16*r) w) (hits : Hits q Y w r δ)
    (capture : Captures Y q t M ε) (d0 : 0 ≤ δ) (ht : 1 ≤ t)
    (kw : k*t ≤ w) (tw : t ≤ w)
    (pos : (n:ℝ) * (1/16:ℝ)^(t+1) ≤ 1/16)
    (neg : (n:ℝ) * (ε+ M*δ) ≤ 1/8) (small : δ ≤ 1/8)
    {f : Signal α} (circuit : Computes k n f) (accept : ∀ x, 0 < p x → 1 ≤ f (X x)) :
    1/2 < mass q (univ.filter fun v => 1 ≤ f (Y v)) := by
  obtain ⟨_,built,hf⟩ := circuit
  obtain ⟨D,E,hd,he,all⟩ := approximate hp hq r0 spread hits capture d0 ht kw built
  obtain ⟨g,hg,lo,hi⟩ := all f hf
  have heavy : 1/16 < mass p (univ.filter fun x => 1 ≤ g (X x)) := by
    have cover := cover_total hp pone D (univ.filter fun x => 1 ≤ g (X x))
      (fun x hx => or_iff_not_imp_left.mpr fun out =>
        mem_filter.mpr ⟨mem_univ _,(accept x hx).trans (lo x out)⟩)
    linarith only [cover,hd.trans pos]
  have miss := output hp hq r0 spread hits (hg.weaken tw) heavy
  let B := univ.filter fun v => g (Y v) < 1
  have cover := cover_total hq qone (E ∪ B) (univ.filter fun v => 1 ≤ f (Y v)) (by
    intro v _
    apply or_iff_not_imp_left.mpr
    intro out
    have ge : 1 ≤ g (Y v) := le_of_not_gt fun h =>
      out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact mem_filter.mpr ⟨mem_univ _,ge.trans (hi v fun h => out (mem_union_left _ h))⟩)
  have bound : mass q (E ∪ B) ≤ 1/8 + 1/8 :=
    (mass_union hq _ _).trans (add_le_add (he.trans neg) (miss.trans small))
  linarith only [cover,bound]

#print axioms separate

end
end SharpSpan.Separation
