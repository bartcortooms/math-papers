import DDigitTarget
import DPoly
import DMonos
import DFiber
import QPair
import ChowAnti

/-! Conditional slopes on the selected rows, and the mean-square cost of
interpolating their remainders. -/
namespace Chow.Deg.DigitProof
noncomputable section
open Finset
open Q.Joint (iline real_line)

structure Entry (ι : Type) where
  n : ℕ
  k : Fin n → ι → ℤ
  v : Fin n → ℝ
  rest : ι → ℝ

def width (D : ℕ) : ℝ := ((D+1:ℕ):ℝ)^(10000*(D+1))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {d B D : ℕ} {H : Finset ι} {F : Finset (Finset ι)}
  {w : Cube ι → ℝ} {P : Cube ι → Prop}

structure Good (D : ℕ) (f : Cube ι → ℝ) (e : Entry ι) : Prop where
  count : e.n ≤ 2*(D+1)
  ranges : (∏ j, Q.vecSize (e.k j)) ≤ width D
  energy_le : energy e.rest ≤ width D
  split : ∀ x, f x = lin e.rest x + ∑ j, (iline (e.k j) x:ℝ) * e.v j

variable (Y : Frame H F w D P) (E : ↥Y.S → Entry ι) {p q r : Cube ι → ℝ}

def Sound (q : Cube ι → ℝ) : Prop :=
  ∀ i : ↥Y.S, Good D (purePart 1 H (fiber H q i)) (E i)

theorem entries (slope : Q.Slope) (hB : 1000 ≤ B) (hD : B+3 ≤ D)
    (st : Tuned d 1 B D H Y.S p (mask w P) q r)
    (part : ∀ x, ∃ (a : ι → ℝ) (c : ℝ), (∀ y, fiber H q x y = c + lin a y) ∧
      ∀ y, purePart 1 H (fiber H q x) y = lin a y) :
    ∃ E : ↥Y.S → Entry ι, Sound Y E q := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨a, c, hq, hpure⟩ := part i.val
  have hr : avg (fun y => (fiber H r i y)^2) ≤ (2:ℝ)^(1000*(D+1)) := by
    calc
      _ ≤ (2:ℝ)^H.card * ms r := cond_le H (fun x => (r x)^2) (fun _ => sq_nonneg _) i
      _ ≤ (2:ℝ)^H.card * 2^B := mul_le_mul_of_nonneg_left st.bound (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by have := st.size; omega)
  have hsmall : err (D+1) ≤ prob (fun y => |c + lin a y + fiber H r i y| ≤ 1) := by
    simp only [← hq]
    exact st.small i i.property
  obtain ⟨n,k,v,u,hn,hk,hu,he⟩ :=
    slope ι (D+1) c a (fiber H r i) 1 (by omega) le_rfl hr hsmall
  simp only [div_one] at he
  refine ⟨⟨n,k,v,u⟩, hn, hk, hu, ?_⟩
  intro x
  change purePart 1 H (fiber H q i) x = lin u x + ∑ j, (iline (k j) x:ℝ) * v j
  rw [hpure]
  simp only [real_line, lin, he, add_mul, sum_add_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def alpha (i : ↥Y.S) (x : Cube ι) := (Y.num i x:ℝ) / Y.den i

def residual (r : Cube ι → ℝ) (x : Cube ι) :=
  r x + ∑ i : ↥Y.S, alpha Y i x * lin (E i).rest x

omit [DecidableEq ι] in
theorem poly_lin (a : ι → ℝ) : Poly 1 (lin a) := by
  refine Poly.sum univ (fun j x => a j * bit (x j)) fun j _ => ?_
  simpa only [chi, prod_singleton] using
    Poly.scale (a j) (Poly.term (ι := ι) {j} (card_singleton j).le)

theorem poly_residual (hd : 1 ≤ d) (hg : Generates d 1 H F q) (hr : Poly d r) :
    Poly d (residual Y E r) := by
  refine Poly.add hr (Poly.sum univ
    (fun (i : ↥Y.S) x => alpha Y i x * lin (E i).rest x) ?_)
  intro i _
  have hp := Y.poly (d-1) (fun _ h => (mem_monos.mp (hg.subset h)).2) i
  have ha : Poly (d-1) (alpha Y i) := by
    change Poly (d-1) (fun x => (Y.num i x:ℝ) / Y.den i)
    simp only [div_eq_inv_mul]
    exact hp.scale (Y.den i)⁻¹
  exact (ha.mul (poly_lin (E i).rest)).mono (by omega)

private theorem lin_ms (a : ι → ℝ) : ms (lin a) = energy a := by
  rw [ms, avg]
  simp only [sq, AntiProof.second]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem sum_ms {σ : Type} [Fintype σ] (f : σ → Cube ι → ℝ)
    (M : ℝ) (hb : ∀ i, ms (f i) ≤ M) :
    ms (fun x => ∑ i, f i x) ≤ (Fintype.card σ:ℝ)^2 * M := by
  have h (x : Cube ι) : (∑ i, f i x)^2 ≤ (Fintype.card σ : ℝ) * ∑ i, (f i x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : σ => (1 : ℝ)) (fun i => f i x)
  calc
    _ ≤ avg (fun x => (Fintype.card σ:ℝ) * ∑ i, (f i x)^2) := avg_mono h
    _ = (Fintype.card σ:ℝ) * ∑ i, ms (f i) := by
      rw [avg_scale]
      simp only [ms, avg, ← sum_div]
      rw [sum_comm]
    _ ≤ (Fintype.card σ:ℝ) * ∑ _ : σ, M :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

private theorem add_ms (u v : Cube ι → ℝ) :
    ms (fun x => u x + v x) ≤ 2 * ms u + 2 * ms v := by
  simp only [ms, ← avg_scale, ← avg_add]
  exact avg_mono fun x => by nlinarith only [sq_nonneg (u x - v x)]

theorem residual_bound (hs : Sound Y E q) (hr : ms r ≤ (2:ℝ)^B) :
    ms (residual Y E r) ≤ 2*(2:ℝ)^B + 2*(Y.S.card:ℝ)^2 * (rangeBound F.card^2 * width D) := by
  have hrow (i : ↥Y.S) :
      ms (fun x => alpha Y i x * lin (E i).rest x) ≤ rangeBound F.card^2 * width D := by
    calc
      _ ≤ avg (fun x => rangeBound F.card^2 * (lin (E i).rest x)^2) := by
        refine avg_mono fun x => ?_
        rw [mul_pow, ← sq_abs (alpha Y i x)]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
        rw [alpha, abs_div]
        exact (div_le_self (abs_nonneg _) (Y.denom i)).trans (Y.bound i x)
      _ = rangeBound F.card^2 * ms (lin (E i).rest) := avg_scale _ _
      _ ≤ _ := by
        rw [lin_ms]
        exact mul_le_mul_of_nonneg_left (hs i).energy_le (sq_nonneg _)
  have hsum := sum_ms (fun (i : ↥Y.S) x => alpha Y i x * lin (E i).rest x) _ hrow
  rw [Fintype.card_coe] at hsum
  rw [mul_assoc (2:ℝ) ((Y.S.card:ℝ)^2)]
  exact (add_ms r _).trans (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num))
    (mul_le_mul_of_nonneg_left hsum (by norm_num)))

end
end Chow.Deg.DigitProof
