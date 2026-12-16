import HierarchySelector

namespace Hierarchy.Switch
noncomputable section
open Finset

variable {ι κ : Type}

def combined (p : Cube ι → ℝ) (h : Cube κ → ℝ) (M : ℝ) :
    Cube (Inputs ι κ) → ℝ :=
  fun x => join (join p (fun _ => 1)) (fun _ => 1) x + M * join (join (fun _ => 1) h) t x

lemma hom_combined {d : ℕ} {p : Cube ι → ℝ} {h : Cube κ → ℝ} (M : ℝ)
    (hp : Homogeneous (d+1) p) (hh : Homogeneous d h) :
    Homogeneous (d+1) (combined p h M) := by
  have h₀ := homogeneous_join (homogeneous_join hp (one_homogeneous κ)) (one_homogeneous Bool)
  have h₁ := homogeneous_join (homogeneous_join (one_homogeneous ι) hh) t_homogeneous
  rw [Nat.zero_add] at h₁
  exact h₀.add (h₁.scale M)

lemma packet_eq (D R : Cube ι → ℝ) (U : Cube κ → ℝ) (a : ℝ) :
    discrepancy D R U a = tri (fun x y => packet (D x) (R x) (U y) a) := by
  funext z
  simp only [discrepancy, tri, packet, join, one_mul, mul_one]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma dominate (p : Cube ι → ℝ) (h U : Cube κ → ℝ) (hal : Aligned h U) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y, U y ≠ 0 → |p x| < M * |h y| := by
  let f (z : Cube ι × Cube κ) := |p z.1| / |h z.2|
  obtain ⟨z, _, hz⟩ := exists_max_image univ f univ_nonempty
  have hn : 0 ≤ f z := by unfold f; positivity
  refine ⟨f z + 1, by linarith, fun x y hu => ?_⟩
  have hh : h y ≠ 0 := left_ne_zero_of_mul (hal y |>.2 hu).ne'
  apply (div_lt_iff₀ (abs_pos.mpr hh)).mp
  have hxy : |p x| / |h y| ≤ f z := hz (x, y) (mem_univ _)
  linarith

lemma compatible {p D R : Cube ι → ℝ} {h U : Cube κ → ℝ} {a : ℝ}
    (hal : Aligned p D) (hal' : Aligned h U) (ha : 0 < a) (hr : ∀ x, |R x| ≤ a/2) :
    ∃ M, Aligned (combined p h M) (discrepancy D R U a) := by
  obtain ⟨M, hm, hd⟩ := dominate p h U hal'
  refine ⟨M, fun z => ?_⟩
  rw [packet_eq]
  let x := ((z ∘ Sum.inl) ∘ Sum.inl)
  let y := ((z ∘ Sum.inl) ∘ Sum.inr)
  simpa only [tri, combined, join, one_mul, mul_one] using
    orient (z ∘ Sum.inr) (hal x) (hal' y) ha (hr x) hm (hd x y)

omit [Fintype κ] [DecidableEq κ] in
lemma avg_parts (F G : Cube ι → ℝ) (b c : ℝ) :
    avg (fun x => F x / b + G x / c) = avg F / b + avg G / c := by
  simp only [avg, sum_add_distrib, add_div, ← sum_div, div_right_comm]

lemma mass (D R : Cube ι → ℝ) (U : Cube κ → ℝ) {a : ℝ}
    (ha : 0 < a) (hr : ∀ x, |R x| ≤ a/2) :
    avg (fun x => |discrepancy D R U a x|) =
      avg (fun x => |D x|)/2 + avg (fun y => |U y|)/4 := by
  rw [packet_eq]
  let F (z : Cube (ι ⊕ κ)) (s : Cube Bool) :=
    |packet (D (z ∘ Sum.inl)) (R (z ∘ Sum.inl)) (U (z ∘ Sum.inr)) a s|
  rw [show (fun x => |tri (fun x y => packet (D x) (R x) (U y) a) x|) =
    (fun z => F (z ∘ Sum.inl) (z ∘ Sum.inr)) from rfl, avg_pair F]
  simp only [F, packet_mass ha (hr _)]
  rw [avg_pair (fun x y => |D x|/2 + |U y|/4)]
  simp only [avg_parts, avg_const]

end
end Hierarchy.Switch
