import DPromoteTail
import DPromoteBound
import DMonos
import DTailTarget

/-! Promotion of a common set of head variables as in §5 of `degrees.md`.
Only the leading part that survives on all the remaining coordinates
is moved to the residual. Its interpolation identity is needed only
where the masked weight is nonzero. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

open PromoteProof in
theorem promote : TailBound → Leading → FiberPoly → DropTop → Promote := by
  intro tail leading fiberPoly dropTop d t ht htd
  obtain ⟨b, hbb, hb⟩ := tail t (by omega)
  have hbd : b ≤ 2^((d+1000)^3) := hbb.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _))
  have hbpos := Nat.lt_two_pow_self (n := (d+1000)^3)
  have hlo := Nat.le_self_pow (a := d+1000) (n := 3) (by decide)
  refine ⟨exponent d b, by unfold exponent; omega, by unfold exponent; omega, ?_⟩
  intro ι _ _ B D H F p w q r P Y hB hD h hg
  have hf : F.card ≤ (H.card+1)^d := by
    refine (card_le_card hg.subset).trans ((monos_bound H (d-t)).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hsize, hmass, hres⟩ := bounds d b hB hD h.size hf Y.count
  have hrow (i : ↥Y.S) :=
    row hb hB hD (fiber H q i.val) (fiber H r i.val)
      (fiberPoly ι d t H q h.main h.tail i.val)
      (ms_fiber_bound H r i.val h.size h.bound) (h.small i.val i.property)
  choose J hJ hj using hrow
  let K := H ∪ univ.biUnion J
  have hHK : H ⊆ K := subset_union_left
  have hJK (i : ↥Y.S) : J i ⊆ K := fun _ hz =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hz⟩)
  have hc : K.card ≤ 2^(exponent d b * D) := by
    apply le_trans _ hsize
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ H.card)
    calc
      _ ≤ ∑ i, (J i).card := card_biUnion_le
      _ ≤ ∑ _i : ↥Y.S, 2^(b*(D+2)) := sum_le_sum fun i _ => hJ i
      _ = _ := by simp
  let g (i : ↥Y.S) := purePart t K (fiber H q i.val)
  let q' (x : Cube ι) := q x - highest t K q x
  let r' (x : Cube ι) := r x + ∑ i : ↥Y.S, ((Y.num i x:ℝ) / Y.den i) * g i x
  obtain ⟨hp',hold,hnew⟩ := dropTop ι d t H K q (by omega) hHK h.main h.tail
  have hr' : Poly d r' := by
    apply h.remainder.add
    apply Poly.sum univ (fun i x => ((Y.num i x:ℝ) / Y.den i) * g i x)
    intro i _
    have hi : Poly (d-t) (fun x => (Y.num i x:ℝ) / Y.den i) := by
      have ha := Y.poly (d-t) (fun M hm => (mem_monos.mp (hg.subset hm)).2) i
      simpa only [div_eq_inv_mul] using ha.scale (Y.den i)⁻¹
    exact (hi.mul (poly_pure (fiber H q i.val) t K)).mono (by omega)
  have he : ms r' ≤ (2:ℝ)^(2^(exponent d b * D)) :=
    (ms_frame Y r g _ h.bound (fun i => hj i K (hJK i))).trans hres
  refine ⟨K,q',r',hHK,hold,⟨hc,h.weights,hp',hnew,hr',he,?_⟩,?_⟩
  · intro x hx
    have hx' : P x := by
      by_contra hn
      exact hx (if_neg hn)
    have hl := leading ι d t D H K F q w P Y (by omega) hHK h.main h.tail hg x hx'
    unfold q' r' g
    rw [h.valid x hx, hl]
    ring
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hmass)) h.mass

#print axioms Chow.Deg.promote
end
end Chow.Deg
