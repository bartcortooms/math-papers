import Embedding

/-! Reducing the number of data and target coordinates independently.
An unused data column is off. Both target selectors are on in each
discarded coordinate. They generate the kernel of the row projection. -/
namespace SharpSpan.Selector
open Finset Separation
open scoped Classical
noncomputable section

variable {α β I J K : Type} [DecidableEq α] [DecidableEq β] [DecidableEq I]
  [DecidableEq J] [DecidableEq K]
variable (a : α ↪ β) (d : J ↪ K)

def index : PinIdx α I J ↪ PinIdx β I K :=
  a.sumMap ((Function.Embedding.refl _).sumMap (d.prodMap (.refl _)))

def free : PinIdx β I K → Prop
  | .inr (.inr (k,_)) => k ∉ Set.range d
  | _ => False

variable [Fintype β] [Fintype I] [Fintype K]

def lift (S : Finset (PinIdx α I J)) : Finset (PinIdx β I K) :=
  S.map (index a d) ∪ univ.filter (free d)

theorem legal : ∀ f ∈ inputs (PinIdx β I K), f ∘ lift a d ∈ inputs (PinIdx α I J) := by
  intro f hf
  rcases hf with ⟨c,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inl ⟨c,rfl⟩
  by_cases hg : free d i
  · exact Or.inl ⟨1,by funext S; simp [lift,hg]⟩
  by_cases h : ∃ j : PinIdx α I J, index a d j = i
  · obtain ⟨j,rfl⟩ := h
    exact Or.inr ⟨j,by funext S; simp [lift,hg]⟩
  · exact Or.inl ⟨0,by
      funext S
      have no : i ∉ S.map (index a d) := fun hi =>
        let ⟨j,_,he⟩ := mem_map.mp hi
        h ⟨j,he⟩
      simp [lift,hg,no]⟩

def project : PinRows I K →ₗ[ZMod 2] PinRows I J where
  toFun z := (z.1,z.2.1 ∘ d,z.2.2 ∘ d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (C : (β → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (B : I → K → ZMod 2)
  (S : Finset (PinIdx α I J))

omit [DecidableEq α] [DecidableEq J] in
private theorem kernel (z : PinRows I K) (hz : project d z = 0) :
    z ∈ Submodule.span (ZMod 2) (pinCols C B '' (lift a d S : Set _)) := by
  let M := Submodule.span (ZMod 2) (pinCols C B '' (lift a d S : Set _))
  have hz' : z.1 = 0 ∧ z.2.1 ∘ d = 0 ∧ z.2.2 ∘ d = 0 := by
    simpa [project] using hz
  have eq : z = ∑ k : K, ((0 : I → ZMod 2), z.2.1 k • shortInc {k}, z.2.2 k • shortInc {k}) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum, hz'.1]
    · funext i; simp [Prod.fst_sum, Prod.snd_sum, sum_apply, shortInc]
    · funext i; simp [Prod.snd_sum, sum_apply, shortInc]
  rw [eq]
  apply Submodule.sum_mem
  intro k _
  by_cases kept : k ∈ Set.range d
  · obtain ⟨j,rfl⟩ := kept
    have mid : z.2.1 (d j) = 0 := congrFun hz'.2.1 j
    have last : z.2.2 (d j) = 0 := congrFun hz'.2.2 j
    rw [mid,last,zero_smul]
    exact M.zero_mem
  have both (b : ZMod 2) : pinCols C B (.inr (.inr (k,b))) ∈ M :=
    Submodule.subset_span ⟨.inr (.inr (k,b)), mem_union_right _ (mem_filter.mpr ⟨mem_univ _,kept⟩),rfl⟩
  have last : ((0 : I → ZMod 2), (0 : K → ZMod 2), shortInc {k}) ∈ M := by
    simpa [pinCols] using both 0
  have mid : ((0 : I → ZMod 2), shortInc {k}, (0 : K → ZMod 2)) ∈ M := by
    simpa [pinCols] using M.sub_mem (both 1) last
  simpa using M.add_mem (M.smul_mem (z.2.1 k) mid) (M.smul_mem (z.2.2 k) last)

omit [DecidableEq α] [DecidableEq J] in
theorem quotient (small : PinIdx α I J → PinRows I J)
    (comm : ∀ i, project d (pinCols C B (index a d i)) = small i) :
    spanSignal (pinCols C B) (pinTarget I K) ∘ lift a d = spanSignal small (pinTarget I J) := by
  funext S
  let M := Submodule.span (ZMod 2) (pinCols C B '' (lift a d S : Set _))
  let N := Submodule.span (ZMod 2) (small '' (S : Set _))
  have img : M.map (project d) = N := by
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change project d (pinCols C B i) ∈ N
      rcases mem_union.mp hi with h | h
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        rw [comm]
        exact Submodule.subset_span ⟨j,hj,rfl⟩
      · have he := (mem_filter.mp h).2
        rcases i with i | (⟨i,b⟩ | ⟨k,b⟩)
        · exact False.elim he
        · exact False.elim he
        have zero : shortInc {k} ∘ d = 0 := by
          funext j
          have ne : d j ≠ k := fun eq => he ⟨j,eq⟩
          simp [shortInc,ne]
        change ((0 : I → ZMod 2),b • (shortInc {k} ∘ d),shortInc {k} ∘ d) ∈ N
        rw [zero,smul_zero]
        exact N.zero_mem
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨_,Submodule.subset_span ⟨index a d i, mem_union_left _ (mem_map.mpr ⟨i,hi,rfl⟩),
        rfl⟩,comm i⟩
  have ker : LinearMap.ker (project (I := I) d) ≤ M :=
    fun z hz => kernel a d C B S z hz
  have eq : N.comap (project d) = M := by
    rw [← img,Submodule.comap_map_eq,sup_eq_left.mpr ker]
  have ok : pinTarget I K ∈ M ↔ pinTarget I J ∈ N := by
    rw [← eq]; rfl
  exact if_congr ok rfl rfl

variable [Fintype α]

def insertBits : (α → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2) where
  toFun x := ∑ i, x i • shortInc {a i}
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

omit [Fintype β] in
theorem insert_single (i : α) : insertBits a (shortInc {i}) = shortInc {a i} := by
  simp [insertBits,shortInc,ite_smul]

omit [Fintype β] in
theorem insert_at (x : α → ZMod 2) (i : α) : insertBits a x (a i) = x i := by
  simp [insertBits,shortInc,sum_apply]

omit [DecidableEq I] [Fintype I] [Fintype β] in
theorem smaller (h : Intersecting C) : Intersecting (C.comp (insertBits a)) := by
  have nz (x : α → ZMod 2) (hx : x ≠ 0) : insertBits a x ≠ 0 := by
    intro eq
    exact hx (funext fun i => by rw [← insert_at a x i,eq]; rfl)
  intro x hx y hy
  exact h _ (nz x hx) _ (nz y hy)

theorem submatrix (e : J ↪ α) (f : K ↪ β) (compat : ∀ j, f (d j) = a (e j)) :
    spanSignal (pinCols C (seedRows C f)) (pinTarget I K) ∘ lift a d =
    spanSignal (pinCols (C.comp (insertBits a)) (seedRows (C.comp (insertBits a)) e))
      (pinTarget I J) := by
  apply quotient
  intro i
  have single {T : Type} [DecidableEq T] (i : T) :
      (Pi.single i 1 : T → ZMod 2) = shortInc {i} := by
    funext j
    by_cases h : j = i
    · subst j; simp [shortInc]
    · simp [shortInc,h]
  rcases i with i | (⟨i,b⟩ | ⟨j,b⟩)
  · change (C (shortInc {a i}),_,_) = (C (insertBits a (shortInc {i})),_,_)
    rw [insert_single]
    rfl
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    change b * C (Pi.single (f (d j)) 1) i = b * C (insertBits a (Pi.single (e j) 1)) i
    rw [compat,single,single,insert_single]
  · have eq : shortInc {d j} ∘ d = shortInc {j} := by
      funext t
      simp [shortInc]
    change ((0 : I → ZMod 2),b • (shortInc {d j} ∘ d),shortInc {d j} ∘ d) =
      (0,b • shortInc {j},shortInc {j})
    rw [eq]

#print axioms quotient
#print axioms submatrix
end
end SharpSpan.Selector
