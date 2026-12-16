import HardSpan
import PinSpan
import Intersect

/-! Pinned selectors and zero padding, for shared circuits of every arity. -/
namespace SharpSpan
open Finset Separation
noncomputable section
open scoped Classical

variable {α β I J : Type} [DecidableEq α] [DecidableEq β] {k n : ℕ}

theorem restrict_circuit (ρ : Finset α → Finset β)
    (base : ∀ f ∈ inputs β, f ∘ ρ ∈ inputs α)
    {f : Signal β} (circuit : Computes k n f) : Computes k n (f ∘ ρ) := by
  obtain ⟨F,built,hf⟩ := circuit
  suffices ∃ G, Built k n G ∧ ∀ g ∈ F, g ∘ ρ ∈ G by
    obtain ⟨G,proof,all⟩ := this
    exact ⟨G,proof,all f hf⟩
  clear hf
  induction built with
  | start => exact ⟨_,.start,base⟩
  | @step n F prev u hu φ hm ih =>
    obtain ⟨G,proof,all⟩ := ih
    refine ⟨_,.step proof (fun i => u i ∘ ρ) (fun i => all _ (hu i)) φ hm,?_⟩
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | old
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (all g old)

variable [Fintype α] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem pin_base (s : I → ZMod 2) (u : J → ZMod 2) :
    ∀ f ∈ inputs (PinIdx α I J), f ∘ pinInput s u ∈ inputs α := by
  intro f hf
  rcases hf with ⟨c,rfl⟩ | ⟨a,rfl⟩
  · exact Or.inl ⟨c,rfl⟩
  rcases a with a | (⟨i,b⟩ | ⟨j,b⟩)
  · exact Or.inr ⟨a,by funext S; simp [pinInput,pinOn]⟩
  · exact Or.inl ⟨if b = s i then 1 else 0,by funext S; simp [pinInput,pinOn]⟩
  · exact Or.inl ⟨if b = u j then 1 else 0,by funext S; simp [pinInput,pinOn]⟩

/-- Lemma 8 for any intersecting code. Both selector bits in every
pair are independent inputs before the circuit is restricted. -/
theorem embedded_span {L : ℕ} (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (hW : (Fintype.card (J → ZMod 2) : ℝ) = (Fintype.card α : ℝ)^(4*L))
    (C : (α → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)) (e : J ↪ α) (h : Intersecting C) :
    HardAt L (spanSignal (pinCols C (seedRows C e)) (pinTarget I J)) := by
  let B := seedRows C e
  obtain ⟨s,u,_,hard⟩ := hard_in_family hL hm hW (seedMap C B)
    (seed_kernel C B (seed_coverage C e h))
  have eq : spanSignal (pinCols C B) (pinTarget I J) ∘ pinInput s u =
      spanSignal (fun i => seedMap C B s (shortInc {i})) u := by
    funext S
    simp only [Function.comp_apply,spanSignal,pin_span_iff C B s u S (seedMap C B s)
      (fun _ => rfl)]
  intro k n t A hk ht htL hw ha hat hn circuit
  apply hard k n t A hk ht htL hw ha hat hn
  rw [← eq]
  exact restrict_circuit _ (pin_base s u) circuit

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

def padCols (e : α ↪ β) (cols : α → W) : β → W :=
  Function.extend e cols 0

omit [Fintype α] in
theorem padded_circuit (e : α ↪ β) (cols : α → W) (u : W)
    (circuit : Computes k n (spanSignal (padCols e cols) u)) :
    Computes k n (spanSignal cols u) := by
  have eq : spanSignal (padCols e cols) u ∘ (fun S : Finset α => S.map e) =
      spanSignal cols u := by
    funext S
    have same : padCols e cols '' (↑(S.map e) : Set β) = cols '' (S : Set α) := by
      rw [coe_map,Set.image_image]
      simp only [padCols,e.injective.extend_apply]
    simp only [Function.comp_apply,spanSignal,same]
  rw [← eq]
  refine restrict_circuit _ ?_ circuit
  intro f hf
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

#print axioms embedded_span
#print axioms padded_circuit

end
end SharpSpan
