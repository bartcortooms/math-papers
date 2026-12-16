import ACGram

/-! A disagreeing coordinate pairs all Walsh summands below the top layer.
This is the only use of the particular form of the input literals. -/
namespace Boundary
open Finset
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ} {k : ℕ}

def kernel (p : Fin n → ℝ) (k : ℕ) (x y : Cube n) : ℝ :=
  ∑ S : Finset (Fin n), if S.card ≤ k then character p S x * character p S y else 0

def edge (p : Fin n → ℝ) (i : Fin n) (k : ℕ) (x y : Cube n) : ℝ :=
  ∑ S ∈ level i k, character p S x * character p S y

theorem project_kernel (p : Fin n → ℝ) (k : ℕ) (b : Cube n → ℝ) (x : Cube n) :
    approx p k b x = ∑ y, mass p y * b y * kernel p k x y := by
  simp only [approx, fourier, kernel, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S _
  split
  next _ =>
    apply sum_congr rfl
    intro y _
    ring
  next _ => simp

theorem strip_kernel (p : Fin n → ℝ) (i : Fin n) (k : ℕ)
    (b : Cube n → ℝ) (x : Cube n) :
    strip p i k b x = ∑ y, mass p y * b y * edge p i k x y := by
  simp only [strip, fourier, edge, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro y _
  ring

theorem boundary (hp : ∀ i, 0 < p i ∧ p i < 1)
    (k : ℕ) (i : Fin n) (x y : Cube n) (hd : x i ≠ y i) :
    kernel p k x y = edge p i k x y := by
  have opp : DL.xi (p i) (x i) * DL.xi (p i) (y i) = -1 := by
    have h : 0 < p i*(1-p i) := mul_pos (hp i).1 (sub_pos.mpr (hp i).2)
    unfold DL.xi
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt h.le, div_eq_iff h.ne']
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy,DL.bit] at hd ⊢
    ring
  let f := fun S : Finset (Fin n) => if S.card ≤ k then
       character p S x * character p S y else 0
  let I := univ.erase i
  have hu : (univ : Finset (Finset (Fin n))) = (insert i I).powerset := by
    simp [I]
  have hl : level i k = I.powerset.filter (fun S => S.card = k) := by
    ext S
    simp [level,I,subset_erase,and_comm]
  change (∑ S, f S) = _
  unfold edge
  rw [hu, sum_powerset_insert (show i ∉ I from notMem_erase i _), ← sum_add_distrib,
      hl, sum_filter]
  apply sum_congr rfl
  intro S hS
  have hi := notMem_mono (mem_powerset.mp hS) (notMem_erase i univ)
  have hc (z : Cube n) :
      character p (insert i S) z = DL.xi (p i) (z i) * character p S z := by
    unfold character
    rw [prod_insert hi]
    rfl
  simp only [f, card_insert_of_notMem hi, hc]
  rcases Nat.lt_trichotomy S.card k with h|h|h
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    linear_combination character p S x * character p S y * opp
  · simp [h]
  · simp [show ¬ S.card ≤ k by omega, show ¬ S.card + 1 ≤ k by omega, h.ne']

def defect (p : Fin n → ℝ) (k : ℕ) (F B : Form n) (x : Cube n) :=
  F.eval x * approx p k B.eval x - approx p k (Form.both F B).eval x

theorem leaf_defect (hp : ∀ i, 0 < p i ∧ p i < 1)
    (k : ℕ) (i : Fin n) (B : Form n) (x : Cube n) :
    defect p k (.var i) B x =
      (Form.var i).eval x * strip p i k B.eval x -
      strip p i k (Form.both (.var i) B).eval x := by
  unfold defect
  rw [project_kernel, project_kernel, strip_kernel, strip_kernel, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : x i = y i
  · simp only [Form.eval, h]; ring
  · rw [boundary hp k i x y h]

end
end Boundary
