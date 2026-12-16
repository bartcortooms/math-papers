import Protocol

/-!
Comparison search on arbitrary binary formulas. A zero-weight subtree
stands for a cut whose root is known to be nonviolated on the promise.
The weights count remaining occurrences, so repeated inputs are allowed.
-/
namespace SharpSpan.Dyadic
noncomputable section

variable {α I J : Type} {X : α → I → Bool} {Y : α → J → Bool}

abbrev Score (I J : Type) := (I → ℝ) × (J → ℝ)

def fails (f : Score I J) (i : I) (j : J) : Prop := f.2 j < f.1 i

inductive Active (X : α → I → Bool) (Y : α → J → Bool) (P : I → J → Prop) :
    ℕ → Score I J → Prop
  | hole {f} (ok : ∀ i j, P i j → ¬ fails f i j) : Active X Y P 0 f
  | leaf {f} (a : α) (ok : ∀ i j, P i j → fails f i j → down X Y a i j) :
      Active X Y P 1 f
  | step {n m f g h} (l : Active X Y P n f) (r : Active X Y P m g)
      (descend : ∀ i j, fails h i j → fails f i j ∨ fails g i j) :
      Active X Y P (n+m) h

variable {P Q : I → J → Prop} {n m d : ℕ} {f : Score I J}

theorem Active.narrow (h : Active X Y P n f) (sub : ∀ i j, Q i j → P i j) :
    Active X Y Q n f := by
  induction h with
  | hole ok => exact .hole fun i j hq => ok i j (sub i j hq)
  | leaf a ok => exact .leaf a fun i j hq => ok i j (sub i j hq)
  | step _ _ desc l r => exact .step l r desc

theorem Active.none (h : Active X Y P n f) (hz : n = 0) :
    ∀ i j, P i j → ¬ fails f i j := by
  induction h with
  | hole ok => exact ok
  | leaf => contradiction
  | step _ _ desc l r =>
    intro i j hP bad
    exact (desc i j bad).elim (l (by omega) i j hP) (r (by omega) i j hP)

theorem Active.single [Nonempty α] (h : Active X Y P n f) (hn : n ≤ 1) :
    ∃ a : α, ∀ i j, P i j → fails f i j → down X Y a i j := by
  induction h with
  | hole ok => exact ⟨Classical.arbitrary α,fun i j hP bad => (ok i j hP bad).elim⟩
  | leaf a ok => exact ⟨a,ok⟩
  | @step n m f g h l r desc ihl ihr =>
    by_cases hz : n = 0
    · obtain ⟨a,ha⟩ := ihr (by omega)
      exact ⟨a,fun i j hP bad =>
        ha i j hP ((desc i j bad).resolve_left (l.none hz i j hP))⟩
    · obtain ⟨a,ha⟩ := ihl (by omega)
      exact ⟨a,fun i j hP bad =>
        ha i j hP ((desc i j bad).resolve_right (r.none (by omega) i j hP))⟩

private def outside (P : I → J → Prop) (g : Score I J) :=
  fun i j => P i j ∧ g.1 i ≤ g.2 j

/-- Cut a subtree containing between one and two thirds of the weight
of the original root. The residual certificate counts the complement. -/
theorem Active.cut_at (h : Active X Y P n f) (m : ℕ) (large : 2 ≤ m)
    (heavy : 2*m < 3*n) :
    ∃ (g : Score I J) (k : ℕ), m ≤ 3*k ∧ 3*k ≤ 2*m ∧ k ≤ n ∧
      Active X Y P k g ∧ Active X Y (outside P g) (n-k) f := by
  induction h with
  | hole => omega
  | leaf => omega
  | @step n r f g v l h desc ihl ihr =>
    have sub (s : Score I J) : ∀ i j, outside P s i j → P i j := fun _ _ z => z.1
    have hole (s : Score I J) : Active X Y (outside P s) 0 s :=
      .hole fun _ _ z => not_lt_of_ge z.2
    by_cases ln : 2*m < 3*n
    · obtain ⟨s,k,lo,hi,le,a,b⟩ := ihl ln
      refine ⟨s,k,lo,hi,by omega,a,?_⟩
      rw [show n+r-k = n-k+r by omega]
      exact .step b (h.narrow (sub s)) desc
    by_cases rn : 2*m < 3*r
    · obtain ⟨s,k,lo,hi,le,a,b⟩ := ihr rn
      refine ⟨s,k,lo,hi,by omega,a,?_⟩
      rw [show n+r-k = n+(r-k) by omega]
      exact .step (l.narrow (sub s)) b desc
    by_cases half : m ≤ 3*n
    · refine ⟨f,n,half,by omega,by omega,l,?_⟩
      rw [show n+r-n = 0+r by omega]
      exact .step (hole f) (h.narrow (sub f)) desc
    · refine ⟨g,r,by omega,by omega,by omega,h,?_⟩
      rw [show n+r-r = n+0 by omega]
      exact .step (l.narrow (sub g)) (hole g) desc

private theorem shrink (small : 3*m ≤ 2*n) (budget : n*2^(d+1) ≤ 3^(d+1)) :
    m*2^d ≤ 3^d := by
  rw [pow_succ,pow_succ,← mul_assoc] at budget
  have le := Nat.mul_le_mul_right (2^d) small
  rw [mul_assoc,mul_assoc 2] at le
  omega

theorem Active.balanced [Nonempty α] (h : Active X Y P n f)
    (violation : ∀ i j, P i j → fails f i j) (budget : n*2^d ≤ 3^d) :
    Protocol X Y d P := by
  induction d generalizing P n f with
  | zero =>
    obtain ⟨a,ha⟩ := h.single (by simpa using budget)
    exact .leaf a fun i j p => ha i j p (violation i j p)
  | succ d ih =>
    by_cases small : n ≤ 1
    · obtain ⟨a,ha⟩ := h.single small
      exact .leaf a fun i j p => ha i j p (violation i j p)
    obtain ⟨g,k,lo,hi,_,l,r⟩ := h.cut_at n (by omega) (by omega)
    refine .split g.1 g.2 ?_ ?_
    · exact ih (l.narrow (fun _ _ z => z.1)) (fun _ _ z => z.2) (shrink hi budget)
    · exact ih r (fun i j z => violation i j z.1) (shrink (by omega) budget)

#print axioms Active.balanced

end
end SharpSpan.Dyadic
