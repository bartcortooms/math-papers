import Separation
import NegativeTest
import ShortCount
import UniformMap

/-!
From a short target fiber and a dual zero test to a lower bound for
a single, fixed binary span predicate. The matrix and target are fixed
before the circuit, the size and even the arity are quantified.
-/
namespace SharpSpan
open Finset Separation
noncomputable section
open scoped Classical

variable {α Ω W : Type} [Fintype α] [DecidableEq α] [AddCommGroup W]
  [Module (ZMod 2) W]

def spanSignal (cols : α → W) (u : W) : Signal α :=
  fun x => if u ∈ Submodule.span (ZMod 2) (cols '' (x : Set α)) then 1 else 0

def HardAt (L : ℕ) (f : Signal α) : Prop :=
  ∀ k n t A : ℕ, 2 ≤ k → 1 ≤ t → 64*t ≤ L → 32*(k*t) ≤ L →
    256*A ≤ L → A ≤ t → n ≤ 2^A → ¬ Computes k n f

omit [DecidableEq α] in
private theorem negatives [Fintype (Module.Dual (ZMod 2) W)] (cols : α → W)
    {u : W} (hu : u ≠ 0) :
    mass (uniformWeight (Module.Dual (ZMod 2) W))
      (univ.filter fun v => 1 ≤ spanSignal cols u (marked (zeroBit cols) v)) ≤ 1/2 := by
  rw [← dual_half hu]
  change _ ≤ ∑ v, if v u = 0 then uniformWeight (Module.Dual (ZMod 2) W) v else 0
  rw [← sum_filter]
  apply mass_mono weightPos
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,span_zero cols v (marked (zeroBit cols) v)
    (fun _ h => mem_marked.mp h) ?_⟩
  have yes := (mem_filter.mp hv).2
  unfold spanSignal at yes
  split at yes
  · assumption
  · norm_num at yes

def fiberWeight (B : Finset (Finset α)) (T : Finset α) : ℝ :=
  if T ∈ B then 1/(B.card:ℝ) else 0

omit [Fintype α] in
theorem fiber_mass (B D : Finset (Finset α)) :
    mass (fiberWeight B) D = ((D.filter (· ∈ B)).card:ℝ) / B.card := by
  simp only [mass,fiberWeight,← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

theorem positive_spread {L : ℕ} (hL : 256 ≤ L) {B : Finset (Finset α)}
    (ne : B.Nonempty) (freq : ∀ S : Finset α, S.card ≤ 2*L →
      ((B.filter (fun T => S ⊆ T)).card:ℝ) ≤
        (B.card:ℝ) * (1/(2^27*(L:ℝ)))^S.card) {w : ℕ} (hw : 32*w ≤ L) :
    SpreadThrough (fiberWeight B) id (2^26*(L:ℝ)) w := by
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have large : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  intro S hs
  rw [fiber_mass,show (contain univ id S).filter (· ∈ B) = B.filter (fun T => S ⊆ T) by
    ext; simp [contain,and_comm]]
  rw [div_le_iff₀ pos,mul_comm _ (B.card:ℝ)]
  apply (freq S (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ pos.le
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith)) _

theorem hard_in_family [Fintype Ω] [Nonempty Ω] [Fintype W] [DecidableEq W]
    {L : ℕ} (hL : 256 ≤ L) (hm : Fintype.card α = 2^34 * L^2)
    (hW : (Fintype.card W : ℝ) = (Fintype.card α : ℝ)^(4*L))
    (A : Ω → (α → ZMod 2) →ₗ[ZMod 2] W)
    (kernel : ∀ x, x ≠ 0 → uniformMean (fun ω => if A ω x = 0 then (1:ℝ) else 0)
      = 1/(Fintype.card W:ℝ)) :
    ∃ (ω : Ω) (u : W), u ≠ 0 ∧ HardAt L (spanSignal (fun i => A ω (shortInc {i})) u) := by
  obtain ⟨ω,u,hu,dep,B,ne,repr,freq⟩ := short_representations hL hm hW A kernel
  let cols := fun i => A ω (shortInc {i})
  letI := dualFintype W
  have good := negative_local cols (k := 2*L) (by
    intro S hn hs
    dsimp [cols]
    rw [shortInc_sum]
    exact (dep S hs (nonempty_iff_ne_empty.mp hn)).1)
  have hp (x) : 0 ≤ fiberWeight B x := by unfold fiberWeight; split <;> positivity
  have pos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have one : mass (fiberWeight B) univ = 1 := by
    rw [fiber_mass,show univ.filter (· ∈ B) = B by ext; simp,div_self pos.ne']
  have accept (x) (hx : 0 < fiberWeight B x) : 1 ≤ spanSignal cols u (id x) := by
    have mem : x ∈ B := by by_contra no; simp [fiberWeight,no] at hx
    have hu' := shortInc_span (A ω) x ((repr x).mp mem).2
    exact le_of_eq (if_pos hu').symm
  refine ⟨ω,u,hu,?_⟩
  intro k n t a hk ht htL hw ha hat hn circuit
  have sep := affine_separation hL hk ht htL hw ha hat hn hp one
    (positive_spread hL ne freq hw) (zeroBit cols)
    (fun i => Module.Dual.eval (ZMod 2) W (cols i)) (fun _ => 1)
    (zeroBit_affine cols) good circuit accept
  exact (not_lt_of_ge (negatives cols hu)) sep

omit [Fintype α] in
theorem HardAt.binary {L : ℕ} {f : Signal α} (hard : HardAt L f) (hL : 256 ≤ L)
    {n : ℕ} (circuit : Computes 2 n f) : 2^(L/256) < n := by
  by_contra! h
  exact hard 2 n (L/64) (L/256) le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) h circuit

def dataBits (j : ℕ) := 2^34 * (2^j)^2
def rowBits (j : ℕ) := (34+2*j)*(4*2^j)

omit [DecidableEq α] in
theorem row_count {j : ℕ} (hm : Fintype.card α = dataBits j) :
    (Fintype.card (Fin (rowBits j) → ZMod 2) : ℝ) =
    (Fintype.card α : ℝ)^(4*2^j) := by
  rw [hm,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have h : (2:ℕ)^(34+2*j) = dataBits j := by
    rw [pow_add,mul_comm 2 j,pow_mul]; rfl
  rw [rowBits,pow_mul,h,Nat.cast_pow]

/-- Every dyadic scale has a fixed binary span predicate requiring more
than 2^(L/256) binary monotone real gates on 2^34 L^2 bits. -/
theorem hard_span (j : ℕ) (hj : 8 ≤ j) :
    ∃ (cols : Fin (dataBits j) → Fin (rowBits j) → ZMod 2) (u : Fin (rowBits j) → ZMod 2),
      u ≠ 0 ∧ ∀ n, Computes 2 n (spanSignal cols u) → 2^(2^j/256) < n := by
  have hL : 256 ≤ 2^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  obtain ⟨A,ker⟩ := map_family (α := Fin (dataBits j)) (W := Fin (rowBits j) → ZMod 2)
  have hm := Fintype.card_fin (dataBits j)
  obtain ⟨ω,u,hu,hard⟩ := hard_in_family hL hm (row_count hm) A ker
  exact ⟨_,u,hu,fun _ => hard.binary hL⟩

#print axioms hard_in_family
#print axioms hard_span

end
end SharpSpan
