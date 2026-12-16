import DMonos
import DRowsBasis
import DPoly
import DMean

/-! The initial affine span in §8 of `degrees.md`. A proper span
would give a nonzero affine functional whose off-hyperplane weight
is small, contradicting diffuseness. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

namespace AffineProof

variable {ι : Type}

/-- Degree-zero and degree-one Walsh characters are affine coordinates. -/
private theorem as_coord (S : Finset ι) (hS : S.card ≤ 1) :
    ∃ i : Option ι, ∀ x : Cube ι, chi S x = Q.coord x i := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hp
  · rw [card_eq_zero.mp h0]
    exact ⟨none, fun x => by simp [chi, Q.coord]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact ⟨some i, fun x => by simp [chi, Q.coord]⟩

private theorem affine [Fintype ι] (H : Finset ι) (a : ↥(monos H 1) → ℝ) :
    ∃ b : Option ι → ℝ, ∀ x, form (monos H 1) a x = Q.aff b x := by
  have hc (j : ↥(monos H 1)) := as_coord j.val (mem_monos.mp j.property).2
  choose i hi using hc
  refine ⟨fun k => ∑ j, if k = i j then a j else 0, ?_⟩
  intro x
  simp only [form, Q.aff, sum_mul, hi]
  rw [sum_comm (s := (univ : Finset (Option ι)))]
  exact sum_congr rfl fun j _ => by simp [ite_mul]

variable [DecidableEq ι]

private theorem same_head (H : Finset ι) (a : ↥(monos H 1) → ℝ) (x y : Cube ι) :
    form (monos H 1) a (mix H x y) = form (monos H 1) a x := by
  apply sum_congr rfl
  intro j _
  apply congrArg (a j * ·)
  apply prod_congr rfl
  intro i hi
  rw [mix, if_pos ((mem_monos.mp j.property).1 hi)]

variable [Fintype ι]

private theorem coefficient (F : Finset (Finset ι)) (a : ↥F → ℝ) (j : ↥F) :
    mom (form F a) j = a j := by
  have h : mom (form F a) j = ∑ i : F, a i * mom (chi i.val) j.val := by
    simp only [mom, avg, form, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [sum_div, mul_sum, mul_div_assoc]
  rw [h]
  simp [mom_chi]

/-- A maximal free set interpolates all permitted rows. When these
already determine every coefficient, there are as many rows as columns. -/
private theorem full (F : Finset (Finset ι)) (A : Finset (Cube ι))
    (hA : ∀ a : ↥F → ℝ, (∀ x ∈ A, form F a x = 0) → ∀ x, form F a x = 0) :
    ∃ S : Finset (Cube ι), S ⊆ A ∧ freeRows F S ∧ F.card ≤ S.card := by
  let C := A.powerset.filter (freeRows F)
  have hc : C.Nonempty := ⟨∅, by simp [C, freeRows]⟩
  obtain ⟨S, hS, hm⟩ := exists_max_image C card hc
  obtain ⟨hs, hfree⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  have hall (x) (hx : x ∈ A) : RowsProof.hull F S x := by
    by_contra hn
    have hi : insert x S ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hx hsub), RowsProof.extend hfree hn⟩
    have h := hm _ hi
    rw [card_insert_of_notMem (RowsProof.outside hn)] at h
    omega
  refine ⟨S, hsub, hfree, ?_⟩
  have hi : LinearIndependent ℝ (fun j : ↥F => fun x : ↥S => chi j.val x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h0 (x) (hx : x ∈ S) : form F a x = 0 := by
      simpa only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun ha ⟨x,hx⟩
    have hz : form F a = fun _ => 0 :=
      funext (hA a fun x hx => hall x hx a h0)
    rw [← coefficient F a j, hz]
    simp [mom, avg]
  simpa only [Fintype.card_coe, Module.finrank_pi] using hi.fintype_card_le_finrank

private theorem determine (H : Finset ι) (w : Cube ι → ℝ) (U : ℕ) (hd : Diffuse w U)
    (a : ↥(monos H 1) → ℝ)
    (ha : ∀ x ∈ univ.filter (keep H w (6*U)), form (monos H 1) a x = 0) :
    ∀ x, form (monos H 1) a x = 0 := by
  obtain ⟨b, hb⟩ := affine H a
  intro x
  by_contra hn
  have h := hd b x (fun e => hn ((hb x).trans e))
  simp only [← hb] at h
  let f (z : Cube ι) := if form (monos H 1) a z = 0 then 0 else w z
  change err (6*U) < avg f at h
  apply h.not_ge
  rw [← avg_cond H f, ← avg_const (ι := ι) (err (6*U))]
  apply avg_mono
  intro z
  by_cases hz : form (monos H 1) a z = 0
  · simp only [cond, f, same_head, hz, if_true, avg_const]
    unfold err
    positivity
  · have hsmall : ¬keep H w (6*U) z :=
      fun hk => hz (ha z (mem_filter.mpr ⟨mem_univ _, hk⟩))
    simp only [cond, f, same_head, if_neg hz]
    exact le_of_not_ge hsmall

end AffineProof

open AffineProof in
theorem affine_start : AffineStart := by
  intro ι _ _ H w U _ hd
  obtain ⟨S, hs, hfree, hcount⟩ := full _ _ (determine H w U hd)
  exact ⟨S, hfree, by simpa using hcount, fun x hx => (mem_filter.mp (hs hx)).2⟩

#print axioms Chow.Deg.affine_start
end
end Chow.Deg
