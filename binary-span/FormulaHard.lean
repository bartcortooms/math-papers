import Formula
import FormulaNegative
import FormulaPair
import FormulaBudget
import Conditioning
import Embedding

/-!
One balanced distribution works simultaneously for the depth and
formula bounds. The two component laws are on actual bit vectors.
-/
namespace SharpSpan.Dyadic
open Finset Separation
noncomputable section
open scoped Classical

variable {α β Ω W : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {t : ℕ}

def OnLevel (p : Finset α → ℝ) (f : Signal α) (b : ℝ) :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ ∀ x, 0 < p x → f x = b

/-- A threshold z accepts precisely where z ≤ g. Under equal mixing the
advantage over guessing is half the difference of the two probabilities. -/
def Difficult (t : ℕ) (f : Signal α) : Prop :=
  ∃ p q, OnLevel p f 1 ∧ OnLevel q f 0 ∧
    ∀ (s d : ℕ) (g : Signal α) (z : ℝ), Form s d g →
      d ≤ t/8 ∨ s ≤ 2^(t/16) →
      prob p (fun x => z ≤ g x) - prob q (fun x => z ≤ g x) ≤ (1/2:ℝ)^(t/4)

theorem Difficult.exact {f : Signal α} (hard : Difficult t f) (ht : 16 ≤ t)
    {s d : ℕ} {g : Signal α} (z : ℝ) (model : Form s d g)
    (correct : ∀ x, z ≤ g x ↔ f x = 1) : t/8 < d ∧ 2^(t/16) < s := by
  obtain ⟨p,q,⟨hp,one,yes⟩,⟨hq,_,no⟩,gap⟩ := hard
  have pos : prob p (fun x => z ≤ g x) = 1 := by
    refine Eq.trans ?_ one
    apply sum_congr rfl
    intro x _
    by_cases h : 0 < p x
    · exact if_pos ((correct x).mpr (yes x h))
    · simp [le_antisymm (not_lt.mp h) (hp x)]
  have neg : prob q (fun x => z ≤ g x) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases h : 0 < q x
    · exact if_neg (by simp [correct,no x h])
    · simp [le_antisymm (not_lt.mp h) (hq x)]
  have forbid : ¬ (d ≤ t/8 ∨ s ≤ 2^(t/16)) := by
    intro small
    have le := gap s d g z model small
    rw [pos,neg,sub_zero] at le
    exact (nontrivial ht).not_ge le
  exact ⟨lt_of_not_ge (fun h => forbid (Or.inl h)),lt_of_not_ge (fun h => forbid (Or.inr h))⟩

theorem Difficult.lift {f : Signal β} (ρ : Finset α → Finset β)
    (legal : ∀ h ∈ inputs β, h ∘ ρ ∈ inputs α)
    (hard : Difficult t (f ∘ ρ)) : Difficult t f := by
  obtain ⟨p,q,⟨hp,hp1,yes⟩,⟨hq,hq1,no⟩,gap⟩ := hard
  obtain ⟨r,hr,hr1,sr,pr⟩ := push p hp hp1 ρ f 1 yes
  obtain ⟨v,hv,hv1,sv,pv⟩ := push q hq hq1 ρ f 0 no
  refine ⟨r,v,⟨hr,hr1,sr⟩,⟨hv,hv1,sv⟩,?_⟩
  intro s d g z model small
  rw [pr,pv]
  exact gap s d _ z (model.restrict ρ legal) small

variable [AddCommGroup W] [Module (ZMod 2) W]

theorem formula_in_family [Fintype Ω] [Nonempty Ω] [Fintype W] [DecidableEq W]
    (ht : 16 ≤ t) (hm : Fintype.card α = 4096*t) (hw : Fintype.card W = 2^(128*t))
    (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W) (kernel : ShortCount.KernelLaw A) :
    ∃ (ω : Ω) (u : W), u ≠ 0 ∧ Difficult t (spanSignal (fun i => A ω (shortInc {i})) u) := by
  obtain ⟨ω,u,hu,dep,miss⟩ := formula_pair (by omega) hm hw A kernel
  let cols := fun i => A ω (shortInc {i})
  let V := Module.Dual (ZMod 2) W
  letI : Fintype V := dualFintype W
  haveI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨Y,law,no,_⟩ := negative_support (t := t) cols u hu (by
    intro S ne hs
    dsimp [cols]
    rw [shortInc_sum]
    exact dep S ne hs)
  let p : Finset α → ℝ := weight (1/16)
  have hp (S) : 0 ≤ p S := weight_nonneg (by norm_num) (by norm_num) S
  obtain ⟨r,hr,hr1,yes,pr⟩ := condition p hp (weight_sum _) (spanSignal cols u)
    (fun x => by unfold spanSignal; split <;> simp) (small_error ht) miss
  obtain ⟨v,hv,hv1,sv,pv⟩ := push (uniformWeight V) weightPos weightTotal
    (marked Y) (spanSignal cols u) 0 (fun i _ => no i)
  refine ⟨ω,u,hu,r,v,⟨hr,hr1,yes⟩,⟨hv,hv1,sv⟩,?_⟩
  intro s d g z model small
  rw [pv]
  have transfer := model.transfer hm hp weightPos (weight_law _ _) law z
    (small.imp_right balance_budget)
  have id (S : Finset α) : marked bit S = S := by ext; simp [bit]
  simp only [id] at transfer
  apply le_trans _ (final_error ht)
  linarith only [transfer,pr (fun x => z ≤ g x)]

theorem difficult_padded (e : α ↪ β) (cols : α → W) (u : W)
    (hard : Difficult t (spanSignal cols u)) : Difficult t (spanSignal (padCols e cols) u) := by
  apply Difficult.lift (fun S : Finset α => S.map e)
  · intro f hf
    rcases hf with ⟨c,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl ⟨c,rfl⟩
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      exact Or.inr ⟨a,by funext S; simp⟩
    · exact Or.inl ⟨0,by
        funext S
        have no : i ∉ S.map e := fun hi =>
          let ⟨a,_,he⟩ := mem_map.mp hi
          h ⟨a,he⟩
        simp [no]⟩
  · have eq : spanSignal (padCols e cols) u ∘ (fun S : Finset α => S.map e) =
        spanSignal cols u := by
      funext S
      have same : padCols e cols '' (↑(S.map e) : Set β) = cols '' (S : Set α) := by
        rw [coe_map,Set.image_image]
        simp only [padCols,e.injective.extend_apply]
      simp only [Function.comp_apply,spanSignal,same]
    rwa [eq]

#print axioms Difficult.exact
#print axioms formula_in_family

end
end SharpSpan.Dyadic
