import DLeadingTarget
import DPoly

/-! Freeze the head signs in the Fourier expansion, then project onto
the pure degree-t terms outside a specified set. -/
namespace Chow.Deg
noncomputable section
open Finset
namespace LeadingProof

variable {ι : Type} [DecidableEq ι] {d : ℕ} {q : Cube ι → ℝ}

theorem chi_mix (M H : Finset ι) (x y : Cube ι) :
    chi M (mix H x y) = chi (M ∩ H) x * chi (M \ H) y := by
  have hdis : Disjoint (M ∩ H) (M \ H) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have he : (M ∩ H) ∪ (M \ H) = M := by
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  calc
    _ = ∏ j ∈ (M ∩ H) ∪ (M \ H), bit (mix H x y j) := by rw [he]; rfl
    _ = _ := by
      rw [prod_union hdis]
      exact congrArg₂ (· * ·)
        (prod_congr rfl fun i hi => by rw [mix, if_pos (mem_inter.mp hi).2])
        (prod_congr rfl fun i hi => by rw [mix, if_neg (mem_sdiff.mp hi).2])

theorem chi_split (M H : Finset ι) (x : Cube ι) :
    chi M x = chi (M ∩ H) x * chi (M \ H) x := by
  simpa only [show mix H x x = x by funext i; simp [mix]] using chi_mix M H x x

variable [Fintype ι]

theorem fiber_expansion (hq : Poly d q) (H : Finset ι) (x : Cube ι) :
    fiber H q x = fun y => ∑ M : Finset ι,
      (mom q M * chi (M ∩ H) x) * chi (M \ H) y := by
  funext y
  refine (congrFun hq.expand (mix H x y)).trans ?_
  simp only [expansion, chi_mix, mul_assoc]

theorem mom_sum {β : Type} (s : Finset β) (f : β → Cube ι → ℝ) (M : Finset ι) :
    mom (fun x => ∑ j ∈ s, f j x) M = ∑ j ∈ s, mom (f j) M := by
  simp only [mom, avg, sum_mul]
  rw [sum_comm, sum_div]

theorem purePart_sum {β : Type} (s : Finset β) (f : β → Cube ι → ℝ) (K : Finset ι)
    (t : ℕ) (y : Cube ι) :
    purePart t K (fun x => ∑ j ∈ s, f j x) y = ∑ j ∈ s, purePart t K (f j) y := by
  simp only [purePart, expansion, mom_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun M _ => ?_
  by_cases h : M.card = t ∧ Disjoint M K <;> simp [h, sum_mul]

theorem purePart_term (a : ℝ) (M K : Finset ι) (t : ℕ) (y : Cube ι) :
    purePart t K (fun z => a * chi M z) y =
      if M.card = t ∧ Disjoint M K then a * chi M y else 0 := by
  rw [purePart, expansion, sum_eq_single M]
  · rw [mom_scale, mom_chi, if_pos rfl, mul_one]
    split <;> simp
  · intro N _ hn
    rw [mom_scale, mom_chi, if_neg hn.symm]
    simp
  · simp

theorem purePart_fiber (hq : Poly d q) (H K : Finset ι) (t : ℕ) (x y : Cube ι) :
    purePart t K (fiber H q x) y = ∑ M : Finset ι,
      if (M \ H).card = t ∧ Disjoint (M \ H) K then
        (mom q M * chi (M ∩ H) x) * chi (M \ H) y else 0 := by
  rw [fiber_expansion hq, purePart_sum univ
    (fun M z => (mom q M * chi (M ∩ H) x) * chi (M \ H) z)]
  exact sum_congr rfl fun _ _ => purePart_term _ _ _ _ _

end LeadingProof
open LeadingProof

theorem fiber_poly : FiberPoly := by
  intro ι _ _ d t H q hq ht x
  rw [fiber_expansion hq H x]
  refine Poly.sum univ (fun M z => (mom q M * chi (M ∩ H) x) * chi (M \ H) z) ?_
  intro M _
  by_cases h : (M \ H).card ≤ t
  · exact Poly.scale _ (Poly.term _ h)
  · simp only [ht M (not_le.mp h), zero_mul]
    exact Poly.zero

#print axioms Chow.Deg.fiber_poly

end
end Chow.Deg
