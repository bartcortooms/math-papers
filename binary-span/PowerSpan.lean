import CircuitPower
import FormulaHard

/-! A balanced distributional lower bound for arbitrary sharing. The
pair of laws is fixed before the circuit or its threshold is chosen. -/
namespace SharpSpan
open Finset Separation Dyadic
noncomputable section
open scoped Classical

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {A : ℕ}

def FourthPower (A : ℕ) (f : Signal α) : Prop :=
  ∃ p q, OnLevel p f 1 ∧ OnLevel q f 0 ∧
    ∀ (n : ℕ) (g : Signal α) (z : ℝ), Computes 2 n g → n ≤ 2^A →
      prob p (fun x => z ≤ g x) ≤ (prob q (fun x => z ≤ g x))^4 + 1/2^A

theorem FourthPower.lift {f : Signal β} (ρ : Finset α → Finset β)
    (legal : ∀ h ∈ inputs β, h ∘ ρ ∈ inputs α)
    (hard : FourthPower A (f ∘ ρ)) : FourthPower A f := by
  obtain ⟨p,q,⟨hp,one,yes⟩,⟨hq,two,no⟩,gap⟩ := hard
  obtain ⟨r,hr,hr1,sr,pr⟩ := push p hp one ρ f 1 yes
  obtain ⟨v,hv,hv1,sv,pv⟩ := push q hq two ρ f 0 no
  refine ⟨r,v,⟨hr,hr1,sr⟩,⟨hv,hv1,sv⟩,?_⟩
  intro n g z model hn
  rw [pr,pv]
  exact gap n _ z (restrict_circuit ρ legal model) hn

variable {Ω W : Type} [AddCommGroup W] [Module (ZMod 2) W]

theorem power_padded (e : α ↪ β) (cols : α → W) (u : W)
    (hard : FourthPower A (spanSignal cols u)) : FourthPower A (spanSignal (padCols e cols) u) := by
  apply FourthPower.lift (fun S : Finset α => S.map e)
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

theorem power_in_family [Fintype Ω] [Nonempty Ω] [Fintype W] [DecidableEq W] {L : ℕ}
    (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (hW : (Fintype.card W : ℝ) = (Fintype.card α : ℝ)^(4*L))
    (M : Ω → (α → ZMod 2) →ₗ[ZMod 2] W) (kernel : ShortCount.KernelLaw M) :
    ∃ (ω : Ω) (u : W), u ≠ 0 ∧
      FourthPower (L/256) (spanSignal (fun i => M ω (shortInc {i})) u) := by
  obtain ⟨ω,u,hu,dep,B,ne,repr,freq⟩ := short_representations hL hm hW M kernel
  let cols := fun i => M ω (shortInc {i})
  let V := Module.Dual (ZMod 2) W
  letI : Fintype V := dualFintype W
  obtain ⟨Y,law,no,a,c,aff⟩ := negative_support (t := L) cols u hu (by
    intro S hn hs
    dsimp [cols]
    rw [shortInc_sum]
    exact dep S hs hn.ne_empty)
  have hp (x) : 0 ≤ fiberWeight B x := by unfold fiberWeight; split <;> positivity
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have one : mass (fiberWeight B) univ = 1 := by
    rw [fiber_mass,show univ.filter (· ∈ B) = B by ext; simp,div_self pos.ne']
  have yes (x) (hx : 0 < fiberWeight B x) : spanSignal cols u x = 1 := by
    have mem : x ∈ B := by by_contra absent; simp [fiberWeight,absent] at hx
    exact if_pos (shortInc_span (M ω) x ((repr x).mp mem).2)
  obtain ⟨q,hq,total,supp,pushq⟩ := push (uniformWeight V) weightPos weightTotal
    (marked Y) (spanSignal cols u) 0 (fun i _ => no i)
  refine ⟨ω,u,hu,fiberWeight B,q,⟨hp,one,yes⟩,⟨hq,total,supp⟩,?_⟩
  intro n g z built hn
  rw [pushq]
  have result := affine_power (by omega : 1 ≤ L/256) (by omega : 256*(L/256) ≤ L)
    hn hp (positive_spread hL ne freq (by omega)) Y a c aff law built z
  simpa only [prob,mass,sum_filter,id] using result

theorem power_selector {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {L : ℕ} (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (hW : (Fintype.card (J → ZMod 2) : ℝ) = (Fintype.card α : ℝ)^(4*L))
    (C : (α → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (e : J ↪ α) (h : Intersecting C) :
    FourthPower (L/256) (spanSignal (pinCols C (seedRows C e)) (pinTarget I J)) := by
  let B := seedRows C e
  obtain ⟨s,u,_,hard⟩ := power_in_family hL hm hW (seedMap C B)
    (seed_kernel C B (seed_coverage C e h))
  have eq : spanSignal (pinCols C B) (pinTarget I J) ∘ pinInput s u =
      spanSignal (fun i => seedMap C B s (shortInc {i})) u := by
    funext S
    simp only [Function.comp_apply,spanSignal,pin_span_iff C B s u S (seedMap C B s)
      (fun _ => rfl)]
  rw [← eq] at hard
  exact FourthPower.lift _ (pin_base s u) hard

#print axioms power_in_family
#print axioms power_selector
end
end SharpSpan
