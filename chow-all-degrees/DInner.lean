import DStop
import DGrowth

/-! Terminating the inner recursion. At the final degree the estimate is
sensitive to the number k of missing directions. This is important when
the new head itself is exponentially large. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

def EndCost (d : ℕ) : Prop :=
  ∃ c ≥ 1, c ≤ 100*(d+1) ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B k : ℕ)
    (H : Finset ι) (F : Finset (Finset ι)) (p w q r : Cube ι → ℝ),
    1000 ≤ B → Stage d 1 B H p w q r → Generates d 1 H F q →
    Ready H F w (B+3) k → Test d p w (2^((Nat.log 2 B + k + 1)^c))

/-- A common activation threshold, uniform over the tail degree. -/
def cutoff (d : ℕ) :=
  2^25 + 100*d + Hierarchy.start (d+1) + 3000 * 2^((d+1000)^3) * (d+1000)^3 + 1000

def InnerCost (d t : ℕ) : Prop :=
  ∃ c ≥ 1, c ≤ (d+1000)^3 ∧ ∃ B₀ : ℕ, B₀ ≤ cutoff d ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ)
    (H : Finset ι) (p w q r : Cube ι → ℝ),
    B₀ ≤ B → Stage d t B H p w q r → Test d p w (Hierarchy.bits t (B^c))

theorem end_cost (hrows : Rows) (htune : Tune) (term : Terminal) (lb : LogBound)
    (d : ℕ) (hd : 1 ≤ d) : EndCost d := by
  obtain ⟨a, ha, hab, work⟩ := term d hd
  obtain ⟨c, hc, hcb, hh⟩ := lb a ha
  refine ⟨c, hc, by omega, ?_⟩
  intro ι _ _ B k H F p w q r hB hs hg hk
  have hb (D : ℕ) (_ : B ≤ D) : D ≤ expcost a B D := by
    exact (Nat.le_mul_of_pos_left D (by positivity : 0 < B^a)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine Test.mono (stopping hrows htune hB hs hg _ hb ?_ hk) (hh B k hB)
  intro D p' q' r' P Y hD hnew hgen
  exact work ι B D H F p' w q' r' P Y hB hD hnew hgen

private theorem scale_inner {d B : ℕ} (hB : 1000 ≤ B) (hd : 1 ≤ d) :
    Nat.log 2 B + (B+1)^d + 1 ≤ B^(2*d+1) := by
  have hb : B+1 ≤ B^2 := by nlinarith
  have hp := Nat.pow_le_pow_left hb d
  rw [← pow_mul] at hp
  have ha := Nat.log_le_self 2 B
  have h2 := Nat.le_self_pow (a := B) (n := 2*d) (by omega)
  rw [pow_succ]
  have h3 := Nat.mul_le_mul_left (B^(2*d)) (show 3 ≤ B by omega)
  omega

private theorem inner_one (d : ℕ) (hd : 1 ≤ d) (terminal : EndCost d) : InnerCost d 1 := by
  obtain ⟨a,ha,hab,work⟩ := terminal
  let u := 2^25 + 100*1
  have hu (v : ℕ) (hv : u ≤ v) := bits_large_at 1 le_rfl v hv
  let c := (2*d+1)*a
  have hc : 1 ≤ c := by unfold c; exact Nat.mul_pos (by omega) ha
  have hcb : c ≤ (d+1000)^3 := by
    refine (Nat.mul_le_mul_left _ hab).trans ?_
    linarith only [Nat.zero_le (d^3), Nat.zero_le (d^2), Nat.zero_le d]
  refine ⟨c, hc, hcb, max 1000 u, by unfold u cutoff; omega, ?_⟩
  intro ι _ _ B H p w q r hB hs
  have hB' : 1000 ≤ B := by omega
  have hmono := all_monomials hs.main H 1
  have hk := start_empty H (B+3) w hs.size d 1
  have ht := work ι B _ H _ p w q r hB' hs hmono hk
  refine ht.mono (le_trans ?_ (hu (B^c) ?_))
  · unfold c
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (scale_inner hB' hd) a)
  · exact (show u ≤ B by omega).trans (Nat.le_self_pow (n := c) (by omega) B)


private theorem inner_step (hrows : Rows) (htune : Tune) (prom : Promote)
    (ib : IterateBound) {d t : ℕ} (ht : 1 ≤ t) (hd : t+1 ≤ d)
    (ih : InnerCost d t) : InnerCost d (t+1) := by
  obtain ⟨b,hb,hbb,u,hub,ih'⟩ := ih
  obtain ⟨a,ha,hab,go⟩ := prom d (t+1) (by omega) hd
  obtain ⟨c,hc,hcb,v,hvb,hv⟩ := ib t a b d ht ha hb (by omega)
  have hvb' : v ≤ cutoff d := by
    have := Nat.mul_le_mul hab hbb
    unfold cutoff Hierarchy.start at *
    omega
  have hc' : c ≤ (d+1000)^3 := by
    linarith only [hcb, Nat.zero_le (d^3), Nat.zero_le (d^2), Nat.zero_le d]
  refine ⟨c, hc, hc', max 1000 (max u v), by unfold cutoff at *; omega, ?_⟩
  intro ι _ _ B H p w q r hB hs
  have hB' : 1000 ≤ B := by omega
  have hg := all_monomials hs.main H (t+1)
  have hk := start_empty H (B+3) w hs.size d (t+1)
  obtain ⟨hstep,hcost⟩ := hv B (by omega)
  refine Test.mono (stopping hrows htune hB' hs hg _ hstep ?_ hk) hcost
  intro D p' q' r' P Y hD hnew hgen
  obtain ⟨K,q'',r'',_,_,hn⟩ := go ι B D H _ p' w q' r' P Y hB' hD hnew hgen
  have huu : u ≤ 2^(a*D) := le_trans (show u ≤ D by omega)
    ((Nat.le_mul_of_pos_left _ ha).trans (Nat.lt_two_pow_self (n := a*D)).le)
  exact ih' ι _ K p' _ q'' r'' huu hn

theorem inner_cost (hrows : Rows) (htune : Tune) (prom : Promote)
    (ib : IterateBound) {d : ℕ} (endc : EndCost d) :
    ∀ t : ℕ, 1 ≤ t → t ≤ d → InnerCost d t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun hd => inner_one d hd endc
  | succ t ht ih =>
    intro hd
    exact inner_step hrows htune prom ib ht hd (ih (by omega))

end
end Chow.Deg
