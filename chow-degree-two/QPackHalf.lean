import QPackSpan

/-! Translate a parity class and divide by two. The coordinate rows of
the lift force the recursion to terminate in a singleton. -/
namespace Chow.Q.PackProof
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {d : ℕ}

private theorem scale_sq (B : Matrix ι (Fin d) ℤ) (u : Row d) (c : ℝ) :
    energy (liftW B (c • u)) = c^2 * energy (liftW B u) := by
  have he (i : ι) : liftW B (c • u) i = c * liftW B u i := by
    simp only [liftW, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [energy, he, mul_pow, ← mul_sum]

theorem halve (B : Matrix ι (Fin d) ℤ) (G : Finset (Vec d)) (R : ℝ)
    (hG : G.Nonempty) (h : ∀ x ∈ G, ∀ y ∈ G, sqLift B (x-y) ≤ R^2) :
    ∃ H : Finset (Vec d), H.Nonempty ∧ directions H ≤ directions G ∧
      (∀ x ∈ H, ∀ y ∈ H, sqLift B (x-y) ≤ (R/2)^2) ∧
      (G.card : ℝ) ≤ 2^Module.finrank ℝ (directions G) * H.card := by
  obtain ⟨S, hS, hsub, hcard, he⟩ := parity_class (directions G) G hG diff_mem
  obtain ⟨z, hz⟩ := hS
  let f (x : Vec d) : Vec d := fun i => (x i - z i) / 2
  have hfx (x : Vec d) (hx : x ∈ S) (i : Fin d) : 2 * f x i = x i - z i := by
    have hh := he x hx z hz i
    unfold f
    omega
  have hinj : Set.InjOn f (↑S : Set (Vec d)) := by
    intro x hx y hy heq
    funext i
    have hx' := hfx x hx i
    have hy' := hfx y hy i
    have heq' := congrFun heq i
    omega
  have hscale (x : Vec d) (hx : x ∈ S) (y : Vec d) (hy : y ∈ S) :
      realVec (f x - f y) = (1/2 : ℝ) • realVec (x-y) := by
    funext i
    have h2 : (2 : ℤ) * (f x i - f y i) = x i - y i := by
      have hx' := hfx x hx i
      have hy' := hfx y hy i
      omega
    have h2' : (2 : ℝ) * ((f x i - f y i : ℤ) : ℝ) = ((x i - y i : ℤ) : ℝ) := by
      exact_mod_cast h2
    change ((f x i - f y i : ℤ) : ℝ) = (1/2 : ℝ) * ((x i - y i : ℤ) : ℝ)
    linarith
  refine ⟨S.image f, (show S.Nonempty from ⟨z,hz⟩).image f, directions_le ?_, ?_, ?_⟩
  · intro _ hfx' _ hfy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hfx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hfy'
    rw [hscale x hx y hy]
    exact (directions G).smul_mem _ (diff_mem x (hsub hx) y (hsub hy))
  · intro _ hfx' _ hfy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hfx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hfy'
    rw [sqLift, hscale x hx y hy, scale_sq]
    have hle := h x (hsub hx) y (hsub hy)
    unfold sqLift at hle
    linarith
  · rw [card_image_of_injOn hinj]
    exact_mod_cast hcard

theorem small_radius (B : Matrix ι (Fin d) ℤ) (hB : basisRows B)
    (G : Finset (Vec d)) (hG : G.Nonempty) (R : ℝ) (hr : 0 ≤ R) (hR : R < 1)
    (h : ∀ x ∈ G, ∀ y ∈ G, sqLift B (x-y) ≤ R^2) :
    G.card = 1 ∧ directions G = ⊥ := by
  have he (x : Vec d) (hx : x ∈ G) (y : Vec d) (hy : y ∈ G) : x = y := by
    funext j
    obtain ⟨i, hi⟩ := hB j
    have hi' : liftW B (realVec (x-y)) i = ((x j - y j : ℤ) : ℝ) := by
      simp [liftW, hi, realVec, ite_mul]
    have hj : (liftW B (realVec (x-y)) i)^2 ≤ sqLift B (x-y) :=
      single_le_sum (f := fun i => (liftW B (realVec (x-y)) i)^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [hi'] at hj
    have hlt := (abs_le_of_sq_le_sq (hj.trans (h x hx y hy)) hr).trans_lt hR
    have hZ : |x j - y j| < (1 : ℤ) := by exact_mod_cast hlt
    rw [abs_lt] at hZ
    omega
  constructor
  · obtain ⟨z, hz⟩ := hG
    refine card_eq_one.mpr ⟨z, ?_⟩
    ext x
    rw [mem_singleton]
    exact ⟨fun hx => he x hx z hz, fun hx => hx.symm ▸ hz⟩
  · apply eq_bot_iff.mpr
    refine directions_le fun x hx y hy => ?_
    rw [he x hx y hy, sub_self, Submodule.mem_bot]
    funext j
    simp [realVec]

end
end Chow.Q.PackProof
