import DLSwitchCore
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
Self-delimiting segments for multiple switching. Before framing there are
16w possible symbols per position. A segment of length n can therefore
hold the original 4w-ary code, n actual answers, and one of 2^n indices.
-/
namespace CircuitTransfer
noncomputable section
open DL.Switch
variable {I : Type} [Fintype I] {w : ℕ}

private def segmentEmbedding (w n : ℕ) (h : Fintype.card I ≤ 2^n) :
    (I × (Fin n → Fin w × Bool × Bool) × (Fin n → Bool)) ↪
      (Fin n → Fin (8*w) × Bool) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← mul_pow, ← mul_pow]
  exact le_of_eq (congrArg (fun r : ℕ => r^n) (by ring))

private def readAt {α : Type} (xs : List α) {n : ℕ} (h : xs.length = n) : Fin n → α :=
  fun k => xs.get (Fin.cast h.symm k)

private theorem readAt_list {α : Type} (xs : List α) {n : ℕ} (h : xs.length = n) :
    List.ofFn (readAt xs h) = xs := by
  subst n
  exact List.ofFn_get xs

private def payload (i : I) (t : Code w) (a : List Bool) : List (Fin (8*w) × Bool) :=
  if h : a.length = t.length ∧ Fintype.card I ≤ 2^t.length then
    List.ofFn (segmentEmbedding w t.length h.2 (i, readAt t rfl, readAt a h.1))
  else
    t.map fun r => (Fin.castLE (by omega : w ≤ 8*w) r.1, false)

private theorem payload_length (i : I) (t : Code w) (a : List Bool) :
    (payload i t a).length = t.length := by
  unfold payload
  split <;> simp

private theorem payload_eq (i : I) (t : Code w) (a : List Bool) {n : ℕ}
    (ht : t.length = n) (ha : a.length = n) (hi : Fintype.card I ≤ 2^n) :
    payload i t a = List.ofFn (segmentEmbedding w n hi (i, readAt t ht, readAt a ha)) := by
  subst n
  rw [payload, dif_pos ⟨ha, hi⟩]

/-- Frame a segment. Even for out-of-budget inputs, its length is unchanged. -/
def pack (i : I) (t : Code w) (a : List Bool) : Code (8*w) :=
  frame (payload i t a)

@[simp] theorem pack_length (i : I) (t : Code w) (a : List Bool) :
    (pack i t a).length = t.length := by
  rw [pack, frame_length, payload_length]

/-- The first segment and the remaining code are uniquely determined
whenever the first segment is nonempty and has room for its index. -/
theorem pack_split {i j : I} {t u : Code w} {a b : List Bool} {v z : Code (8*w)}
    (ht : 0 < t.length) (hu : 0 < u.length)
    (hta : a.length = t.length) (hub : b.length = u.length)
    (hi : Fintype.card I ≤ 2^t.length) (hj : Fintype.card I ≤ 2^u.length)
    (he : pack i t a ++ v = pack j u b ++ z) :
    i = j ∧ t = u ∧ a = b ∧ v = z := by
  have left : payload i t a ≠ [] := by
    intro empty
    rw [← payload_length i t a, empty, List.length_nil] at ht
    exact (lt_irrefl _ ht)
  have right : payload j u b ≠ [] := by
    intro empty
    rw [← payload_length j u b, empty, List.length_nil] at hu
    exact (lt_irrefl _ hu)
  obtain ⟨same, tail⟩ := frame_split _ _ v z left right he
  have len : u.length = t.length := by
    rw [← payload_length j u b, ← payload_length i t a, same]
  rw [payload_eq i t a rfl hta hi,
      payload_eq j u b len (hub.trans len) (len ▸ hj)] at same
  have equal := (segmentEmbedding w t.length hi).injective (List.ofFn_injective same)
  simp only [Prod.mk.injEq] at equal
  refine ⟨equal.1, ?_, ?_, tail⟩
  · simpa only [readAt_list] using congrArg List.ofFn equal.2.1
  · simpa only [readAt_list] using congrArg List.ofFn equal.2.2

#print axioms pack_length
#print axioms pack_split

end
end CircuitTransfer
