import Comparison

/-! A legal comparison tree must answer correctly on every promised
pair, independently of any matrix used in a lower bound. -/
namespace SharpSpan.Dyadic
open Matrix
noncomputable section
open scoped Classical

variable {α I J : Type}

def down (X : α → I → Bool) (Y : α → J → Bool) (i : α) (x : I) (y : J) :=
  X i x = true ∧ Y i y = false

inductive Protocol (X : α → I → Bool) (Y : α → J → Bool) :
    ℕ → (I → J → Prop) → Prop
  | leaf {d P} (i : α) (ok : ∀ x y, P x y → down X Y i x y) : Protocol X Y d P
  | split {d P} (a : I → ℝ) (b : J → ℝ)
      (left : Protocol X Y d (fun x y => P x y ∧ b y < a x))
      (right : Protocol X Y d (fun x y => P x y ∧ a x ≤ b y)) : Protocol X Y (d+1) P

def Legal (l r : Matrix I J ℝ → Matrix I J ℝ) :=
  ∃ (a : I → ℝ) (b : J → ℝ),
    l = cut (fun x y => b y < a x) ∧ r = cut (fun x y => a x ≤ b y)

theorem cuts_comm (R S : I → J → Prop) (A : Matrix I J ℝ) :
    cut R (cut S A) = cut S (cut R A) := by
  ext i j
  by_cases h : R i j <;> simp [cut,h]

variable {X : α → I → Bool} {Y : α → J → Bool} {d t : ℕ} {P : I → J → Prop}

theorem Protocol.toTree (p : Protocol X Y d P)
    (A : Matrix I J ℝ) (support : ∀ i j, A i j ≠ 0 → P i j) :
    Separates (fun i => cut (down X Y i)) Legal d A := by
  induction p generalizing A with
  | leaf i ok =>
    apply Separates.leaf i
    ext x y
    by_cases h : A x y = 0
    · simp [cut,h]
    · simp [cut,ok x y (support x y h)]
  | split a b _ _ ihl ihr =>
    refine .split (l := cut (fun x y => b y < a x))
      (r := cut (fun x y => a x ≤ b y)) ⟨a,b,rfl,rfl⟩ (ihl _ ?_) (ihr _ ?_)
    · intro x y h
      by_cases le : b y < a x
      · exact ⟨support x y (by simpa [cut,le] using h),le⟩
      · simp [cut,le] at h
    · intro x y h
      by_cases le : a x ≤ b y
      · exact ⟨support x y (by simpa [cut,le] using h),le⟩
      · simp [cut,le] at h

variable [Fintype I] [Fintype J]

theorem protocol_gap (p : Protocol X Y d P)
    (A : Matrix I J ℝ) (support : ∀ i j, A i j ≠ 0 → P i j)
    (a b : ℝ) (split : a ≤ sn 3 A + (a+b)/2)
    (bound : ∀ i, sn 3 (cut (down X Y i) A) ≤ (1/2:ℝ)^t) :
    a - b ≤ 2 * 16^d * (1/2:ℝ)^t := by
  refine gap (sn 3) (fun i => cut (down X Y i)) Legal ?_ ?_ (p.toTree A support)
    a b split bound
  · rintro l r ⟨u,v,rfl,rfl⟩ M
    have eq : cut (fun i j => v j < u i) M + cut (fun i j => u i ≤ v j) M = M := by
      ext i j
      rcases lt_or_ge (v j) (u i) with h|h
      · simp [cut,h,h.not_ge]
      · simp [cut,h,not_lt.mpr h]
    have bound := triangle 3 (cut (fun i j => v j < u i) M) (cut (fun i j => u i ≤ v j) M)
    rw [eq] at bound
    exact bound
  · rintro l r ⟨u,v,rfl,rfl⟩ M i
    simp only [cuts_comm (down X Y i)]
    exact comparison16 u v _

#print axioms protocol_gap

end
end SharpSpan.Dyadic
