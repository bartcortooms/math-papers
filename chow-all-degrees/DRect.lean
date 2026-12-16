import DTailTarget

/-! Charge columns touching the exceptional head to their vertex capacities.
Each remaining column occurs in at least one of the covered families. -/
namespace Chow.Deg
noncomputable section
open Finset

namespace RectProof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t R : ℕ}

private theorem charge (W : Finset ι → ℝ) (H : Finset ι) (F : Finset (Finset ι))
    (T : ℝ) (hw : ∀ S, 0 ≤ W S) (hs : ∀ S, S.card ≠ t → W S = 0)
    (hv : ∀ v, (∑ S : Finset ι, if v ∈ S then W S else 0) ≤ 1)
    (hf : ∀ I ∈ F, (∑ S ∈ I.powerset, W S) ≤ T)
    (cover : ∀ S : Finset ι, S.card = t → Disjoint S H → ∃ I ∈ F, S ⊆ I) :
    (∑ S, W S) ≤ (H.card:ℝ) + F.card * T := by
  let head (S : Finset ι) (v : ι) := if v ∈ S then W S else 0
  let rows (S I : Finset ι) := if S ⊆ I then W S else 0
  have hn (S v) : 0 ≤ head S v := by unfold head; split <;> first | exact hw S | exact le_rfl
  have rn (S I) : 0 ≤ rows S I := by unfold rows; split <;> first | exact hw S | exact le_rfl
  have part (S : Finset ι) : W S ≤ (∑ v ∈ H, head S v) + ∑ I ∈ F, rows S I := by
    by_cases h : Disjoint S H
    · refine le_add_of_nonneg_of_le (sum_nonneg fun v _ => hn S v) ?_
      by_cases he : S.card = t
      · obtain ⟨I, hi, hsub⟩ := cover S he h
        have hI : rows S I = W S := if_pos hsub
        exact hI.ge.trans (single_le_sum (f := rows S) (fun I _ => rn S I) hi)
      · rw [hs S he]
        exact sum_nonneg fun I _ => rn S I
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun I _ => rn S I)
      obtain ⟨v, hvs, hvh⟩ := Finset.not_disjoint_iff.mp h
      have hV : head S v = W S := if_pos hvs
      exact hV.ge.trans (single_le_sum (f := head S) (fun v _ => hn S v) hvh)
  have rowsum (I : Finset ι) : (∑ S, rows S I) = ∑ S ∈ I.powerset, W S := by
    unfold rows
    rw [← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  calc
    _ ≤ ∑ S, ((∑ v ∈ H, head S v) + ∑ I ∈ F, rows S I) := sum_le_sum fun S _ => part S
    _ = (∑ v ∈ H, ∑ S, head S v) + ∑ I ∈ F, ∑ S ∈ I.powerset, W S := by
      rw [sum_add_distrib, sum_comm, sum_comm (t := F)]
      simp only [rowsum]
    _ ≤ (∑ _v ∈ H, (1:ℝ)) + ∑ _I ∈ F, T :=
      add_le_add (sum_le_sum fun v _ => hv v) (sum_le_sum hf)
    _ = _ := by simp

private theorem on_group (vec : Vector) (A w : ι → Finset ι → ℝ)
    (G : Finset (Cube ι × Cube ι)) (J : Cube ι × Cube ι → Finset ι) (hR : 2^30 ≤ R)
    (hG : (Fintype.card (Cube ι):ℝ)^2 ≤ R * (G.card:ℝ))
    (hr : ∀ z ∈ G, (∑ S : Finset ι, if Disjoint S (J z) then (diffCol A z S)^2 else 0) ≤ (R:ℝ))
    (hc : cap t A w) (I : Finset ι)
    (hh : G.card ≤ 2 * (G.filter (fun z => Disjoint I (J z))).card) :
    (∑ S ∈ I.powerset, ∑ i, w i S) ≤ (R:ℝ)^4 := by
  let E := G.filter (fun z => Disjoint I (J z))
  have hmass : (Fintype.card (Cube ι):ℝ)^2 ≤ 2*(R:ℝ)*E.card := by
    have hhalf : (G.card:ℝ) ≤ 2*(E.card:ℝ) := by exact_mod_cast hh
    refine hG.trans ((mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg R)).trans_eq ?_)
    ring
  have hgood (z) (hz : z ∈ E) : (∑ S ∈ I.powerset, (diffCol A z S)^2) ≤ (R:ℝ) := by
    obtain ⟨hzG, hdis⟩ := mem_filter.mp hz
    have h := hr z hzG
    rw [← sum_filter] at h
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) h
    intro S hs
    exact mem_filter.mpr ⟨mem_univ _, hdis.mono_left (mem_powerset.mp hs)⟩
  rw [sum_comm]
  refine le_trans ?_ (vec ι R A I.powerset E hR hmass hgood)
  refine sum_le_sum fun i _ => le_min (sum_le_sum fun S _ => (hc.1 i S).2) ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => (hc.1 i S).1).trans ?_
  exact (hc.2.2.1 i).trans (by exact_mod_cast (show 1 ≤ R by omega))

end RectProof

open RectProof in
theorem rect : Cover → Vector → Rect := by
  intro cover vec ι _ _ t R A w ht hR htR hx hc
  obtain ⟨G, J, hG, hj⟩ := hx
  have hne : G.Nonempty := by
    apply card_pos.mp
    have hpos : (0:ℝ) < R * (G.card:ℝ) := lt_of_lt_of_le (by positivity) hG
    exact Nat.cast_pos.mp (pos_of_mul_pos_right hpos (Nat.cast_nonneg R))
  obtain ⟨H, F, hH, hF, hcov, half⟩ :=
    cover ι _ t R G J ht hR htR hne (fun z hz => (hj z hz).1)
  let W (S : Finset ι) := ∑ i, w i S
  have hw (S) : 0 ≤ W S := sum_nonneg fun i _ => (hc.1 i S).1
  have hs (S : Finset ι) (h : S.card ≠ t) : W S = 0 :=
    sum_eq_zero fun i _ => hc.2.1 i S h
  have hv (v : ι) : (∑ S : Finset ι, if v ∈ S then W S else 0) ≤ 1 := by
    calc
      _ = ∑ S : Finset ι, ∑ i, if v ∈ S then w i S else 0 := by
        refine sum_congr rfl fun S _ => ?_
        by_cases h : v ∈ S <;> simp [h, W]
      _ ≤ _ := by rw [sum_comm]; exact hc.2.2.2 v
  have hf (I) (hi : I ∈ F) : (∑ S ∈ I.powerset, W S) ≤ (R:ℝ)^4 :=
    on_group vec A w G J hR hG (fun z hz => (hj z hz).2) hc I (half I hi)
  have h2 : (2:ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
  have h1 : (1:ℝ) ≤ R := by linarith
  rw [sum_comm]
  calc
    _ ≤ (H.card:ℝ) + F.card * (R:ℝ)^4 := charge W H F _ hw hs hv hf hcov
    _ ≤ (R:ℝ)^4 + (R:ℝ)^(6*t) * (R:ℝ)^4 :=
      add_le_add (by exact_mod_cast hH)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity))
    _ ≤ (R:ℝ)^(6*t) * (R:ℝ)^4 + (R:ℝ)^(6*t) * (R:ℝ)^4 :=
      add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) le_rfl
    _ = (R:ℝ)^(6*t+4) * 2 := by rw [pow_add, mul_two]
    _ ≤ (R:ℝ)^(6*t+4) * (R:ℝ)^2 := by
      refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
      simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 2)
    _ = _ := by rw [← pow_add]

#print axioms rect

end
end Chow.Deg
