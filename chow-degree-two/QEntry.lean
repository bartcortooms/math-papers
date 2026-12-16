import QPair

/-! The integer interpolants and conditional decompositions carried by
the points of the chosen affine basis. -/
namespace Chow.Q
noncomputable section
open Finset
open scoped Classical
namespace Joint

variable {ι κ : Type}

structure Entry (ι κ : Type) where
  A : Option ι → ℤ
  n : ℕ
  k : Fin n → κ → ℤ
  v : Fin n → ℝ
  r : κ → ℝ

variable [Fintype ι] [Fintype κ] {L s : ℕ} {S : Finset (Cube ι)}
    {D : Cube ι → ℕ} {a : κ → Option ι → ℝ} {t : ℝ}

structure Good (L : ℕ) (D : Cube ι → ℕ) (a : κ → Option ι → ℝ) (t : ℝ)
    (i : ↥S) (e : Entry ι κ) : Prop where
  size : vecSize e.A ≤ radius L (Fintype.card ι) (D i)
  nz : iaff e.A i ≠ 0
  zero : ∀ z ∈ S, z ≠ i.val → iaff e.A z = 0
  number : e.n ≤ 2*D i
  width : (∏ j, vecSize (e.k j)) ≤ (D i:ℝ)^(10000*D i)
  remainder : energy e.r ≤ (D i:ℝ)^(10000*D i)
  split : ∀ j, aff (a j) i / t = e.r j + ∑ l, e.v l * (e.k l j:ℝ)

private theorem constant_form (hL : 1000 ≤ L) (d : ℕ) :
    ∃ k : Option ι → ℤ, vecSize k ≤ radius L (Fintype.card ι) d ∧
      ∀ x, iaff k x = 1 := by
  let k (i : Option ι) := Option.elim i (1 : ℤ) (fun _ => 0)
  refine ⟨k, ?_, ?_⟩
  · have hk : vecSize k = 2 := by norm_num [vecSize, Fintype.sum_option, k, Option.elim]
    rw [hk, radius]
    have hc : 2 ≤ coeffParam L (Fintype.card ι) d := by
      unfold coeffParam
      split <;> omega
    have hc' : (2:ℝ) ≤ coeffParam L (Fintype.card ι) d := by exact_mod_cast hc
    exact hc'.trans (le_self_pow₀ (by linarith) (by omega))
  · intro x
    simp [iaff, k, icoord, Fintype.sum_option, Option.elim]

variable [DecidableEq ι] [DecidableEq κ]

private theorem isolate_row (hI : Isolate) (hL : 1000 ≤ L) (hs : Selected L s S D)
    (i : ↥S) :
    ∃ k : Option ι → ℤ, vecSize k ≤ radius L (Fintype.card ι) (D i) ∧
      iaff k i ≠ 0 ∧ ∀ z ∈ S, z ≠ i.val → iaff k z = 0 := by
  obtain ⟨b, hnz, hvan, ha⟩ := hs.rows i i.property
  by_cases ex : ∃ z, aff b z = 0
  · let d := coeffParam L (Fintype.card ι) (D i)
    have hd : 1000 ≤ d := by unfold d coeffParam; split <;> omega
    have hp : err d ≤ prob (fun z => aff b z = 0) := by
      by_cases h : D i = L
      · obtain ⟨z, hz⟩ := ex
        have h1 : 1 ≤ ∑ u, if aff b u = 0 then (1:ℝ) else 0 := by
          refine le_trans ?_ (single_le_sum (f := fun u => if aff b u = 0 then (1:ℝ) else 0)
            (fun u _ => by by_cases h : aff b u = 0 <;> simp [h]) (mem_univ z))
          simp [hz]
        have hcard : (Fintype.card (Cube ι) : ℝ) = 2^Fintype.card ι := by simp [Cube]
        have h2 : Fintype.card ι ≤ d := by simp [d, coeffParam, h]; omega
        unfold err prob avg
        rw [hcard]
        exact (one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^Fintype.card ι)
          (pow_le_pow_right₀ (by norm_num) h2)).trans (div_le_div_of_nonneg_right h1 (by positivity))
      · simpa only [d, coeffParam, if_neg h] using ha.resolve_left h
    obtain ⟨k, hk, hkx, hkz⟩ := hI ι d b i hd hnz hp
    exact ⟨k, hk, hkx, fun z hz hn => hkz _ (hvan z hz hn)⟩
  · obtain ⟨k, hk, hk1⟩ := constant_form (ι := ι) hL (D i)
    exact ⟨k, hk, (hk1 i).symm ▸ (one_ne_zero : (1:ℤ) ≠ 0),
      fun z hz hn => (ex ⟨z, hvan z hz hn⟩).elim⟩

theorem entries (hI : Isolate) (hA : Slope) (u : Option ι × Option ι → ℝ)
    {q : Cube κ → ℝ} (hL : 1000 ≤ L) (hq : smallQuad L q) (hs : Selected L s S D)
    (ht : 1 ≤ t) (hsmall : ∀ x ∈ S, err (D x) ≤ prob (fun y => |model u a q x y| ≤ t)) :
    ∃ E : ↥S → Entry ι κ, ∀ i, Good L D a t i (E i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨A, hsize, hnz, hz⟩ := isolate_row hI hL hs i
  have hd := hs.lo i i.property
  have hq' := hq.2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 1000 hd))
  obtain ⟨n,k,v,r,hn,hk,hr,he⟩ := hA κ (D i) (headPart u i) (fun j => aff (a j) i)
    q t (hL.trans hd) ht hq' (hsmall _ i.property)
  exact ⟨⟨A,n,k,v,r⟩, hsize, hnz, hz, hn, hk, hr, he⟩

end Joint
end
end Chow.Q
