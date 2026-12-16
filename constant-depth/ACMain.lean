import ACBoundary

/-! Propagate the one-layer estimate through gates, then read off the
mean-square error and the fooling error under the matching distribution. -/
namespace Boundary
open Finset
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ} {k d m : ℕ} {δ : ℝ} {P : Cube n → ℝ}

def small (P f : Cube n → ℝ) (a : ℝ) : Prop := (∑ x, P x * f x ^ 2) ≤ a^2

private theorem cross (hn : ∀ x, 0 ≤ P x) {f g : Cube n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : small P f a) (hg : small P g b) :
    |∑ x, P x * (f x * g x)| ≤ a*b := by
  let u := fun (F : Cube n → ℝ) x => Real.sqrt (P x) * F x
  have he (x : Cube n) (F G : Cube n → ℝ) : u F x * u G x = P x * (F x * G x) := by
    unfold u
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hn x)]
  have cu := sum_mul_sq_le_sq_mul_sq univ (u f) (u g)
  simp only [sq, he] at cu
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb), sq_abs, mul_pow]
  rw [sq]
  exact cu.trans (mul_le_mul (by simpa only [small,sq] using hf)
    (by simpa only [small,sq] using hg)
    (sum_nonneg fun x _ => mul_nonneg (hn x) (mul_self_nonneg _)) (sq_nonneg _))

private theorem plus (hn : ∀ x, 0 ≤ P x) {f g : Cube n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : small P f a) (hg : small P g b) :
    small P (fun x => f x + g x) (a+b) := by
  have hc := (le_abs_self _).trans (cross hn ha hb hf hg)
  have he (x : Cube n) : P x * (f x + g x)^2 =
      P x * f x ^ 2 + P x * g x ^ 2 + 2 * (P x * (f x * g x)) := by ring
  unfold small at *
  simp only [he, sum_add_distrib, ← mul_sum]
  linarith

private theorem minus {f : Cube n → ℝ} {a : ℝ} (hf : small P f a) :
    small P (fun x => -f x) a := by simpa [small] using hf

private theorem gate (hn : ∀ x, 0 ≤ P x) (G : Form n) {f : Cube n → ℝ} {a : ℝ}
    (hf : small P f a) : small P (fun x => G.eval x * f x) a := by
  refine le_trans (sum_le_sum ?_) hf
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hn x)
  rcases G.range x with h|h <;> simp [h, sq_nonneg]

private theorem neg_defect (p : Fin n → ℝ) (k : ℕ) (F B : Form n) :
    defect p k (.neg F) B = (fun x => -defect p k F B x) := by
  funext x
  unfold defect
  simp only [project_kernel, Form.eval, sub_mul, one_mul, mul_sub, sum_sub_distrib]
  ring

private theorem pair_defect (p : Fin n → ℝ) (k : ℕ) (F G B : Form n) :
    defect p k (.both F G) B =
      (fun x => F.eval x * defect p k G B x + defect p k F (.both G B) x) := by
  funext x
  have h : (Form.both (.both F G) B).eval = (Form.both F (.both G B)).eval := by
    funext y
    simp [Form.eval, mul_assoc]
  unfold defect
  rw [h,Form.eval]
  ring

theorem path_bound (_hd : 1 ≤ d) (hdlt : 0 ≤ δ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hn : ∀ x, 0 ≤ P x) (hP : Matches p P (2*k)) (hl : LayerBound p k d m δ)
    (F B : Form n) (hs : F.size + B.size ≤ m)
    (hf : F.depth false ≤ d) (hb : B.depth true < d) :
    small P (defect p k F B) (2*F.size*δ) := by
  induction F generalizing B with
  | one =>
    simp [small, defect, Form.eval, Form.size]
  | var i =>
    have bound (G : Form n) (s : G.size ≤ m) (t : G.depth false ≤ d) :
        small P (strip p i k G.eval) δ :=
      (strip_sq hp hP i G).trans (hl G s t)
    have hbd : B.depth false ≤ d := by
      cases B <;> simp [Form.depth] at hb ⊢ <;> omega
    simp only [Form.size] at hs
    have hu := gate hn (.var i) (bound B (by omega) hbd)
    have hv := bound (.both (.var i) B) hs (by simp [Form.depth]; omega)
    rw [show (2:ℝ)*(Form.var i).size*δ = δ+δ by simp [Form.size,two_mul]]
    rw [show defect p k (.var i) B = _ from funext (leaf_defect hp k i B)]
    exact plus hn hdlt hdlt hu (minus hv)
  | neg F ih =>
    rw [neg_defect]
    exact minus (ih B hs hf hb)
  | both F G ihf ihg =>
    simp only [Form.size] at hs
    simp only [Form.depth, Bool.false_eq_true, ↓reduceIte] at hf
    have g1 := G.depthOpen
    have f1 : F.depth false ≤ d := by
      cases F <;> simp [Form.depth] at hf ⊢ <;> omega
    have g2 : G.depth false ≤ d := by
      cases G <;> simp [Form.depth] at hf ⊢ <;> omega
    have hg := gate hn F (ihg B (by omega) g2 hb)
    have hh := ihf (.both G B) (by simp only [Form.size]; omega) f1
      (by simp [Form.depth]; omega)
    rw [pair_defect, show (2:ℝ)*(Form.both F G).size*δ =
        2*G.size*δ + 2*F.size*δ by simp [Form.size]; ring]
    exact plus hn (by positivity) (by positivity) hg hh

theorem transfer : Target := by
  intro n d m k p P F δ hd _hk hδ hp hn hP hs hf hl
  have hu := path_bound hd hδ hp hn hP hl F .one (by simpa [Form.size]) hf hd
  have hF : (Form.both F .one).eval = F.eval := by funext x; simp [Form.eval]
  have h : small P (fun x => F.eval x - approx p k F.eval x) (2*m*δ) := by
    have hh : small P (fun x => F.eval x - approx p k F.eval x) (2*F.size*δ) := by
      simpa only [small, defect, hF, show (Form.one (n:=n)).eval = (fun _ => 1) by rfl,
        approx_one hp, mul_one] using hu
    exact le_trans hh (by gcongr)
  refine ⟨h,?_⟩
  have ho : small P (fun _ => 1) 1 := by
    simp [small, show ∑ x, P x = 1 from DL.local_total _ _ _ (toLocal hP)]
  have he := cross hn (by positivity) (by norm_num) h ho
  simpa only [mul_one, mul_sub, sum_sub_distrib, mean_approx hp hP] using he

#print axioms transfer

end
end Boundary
