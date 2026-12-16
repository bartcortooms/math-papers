import DRestore
import DPoly
import DMonos

/-! Test only at the successful stopping threshold. Raising the threshold
index strictly increases the span until that point. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d t B : ℕ} {p q r w : Cube ι → ℝ}
    {H : Finset ι} {F : Finset (Finset ι)}

theorem start_empty (H : Finset ι) (D : ℕ) (w : Cube ι → ℝ)
    (hB : H.card ≤ B) (d t : ℕ) : Ready H (monos H (d-t)) w D ((B+1)^d) := by
  refine ⟨∅, by simp [freeRows], ?_, by simp⟩
  rw [card_empty, zero_add]
  exact (monos_bound _ _).trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hB) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem all_monomials (hp : Poly d q) (H : Finset ι) (t : ℕ) :
    Generates d t H (monos H (d-t)) q := by
  refine ⟨Subset.rfl, fun M hm hne => mem_monos.mpr ⟨inter_subset_right, ?_⟩⟩
  have hc : M.card ≤ d := le_of_not_gt fun h => hne (hp.out _ h)
  have := card_sdiff_add_card_inter M H
  omega

theorem cubic_monomials {K : Finset ι} (hp : Poly 3 q) (ht : TailDeg 2 H q) (h : H ⊆ K) :
    Generates 3 1 K (mixed H K) q := by
  refine ⟨filter_subset _ _, ?_⟩
  intro M hm hne
  refine mem_filter.mpr ⟨(all_monomials hp K 1).top M hm hne, ?_⟩
  have hc : (M \ H).card ≤ 2 := le_of_not_gt fun hu => hne (ht M hu)
  have he : (M ∩ K) \ H = (M \ H) ∩ K := by ext; simp; tauto
  have hs : (M \ H) \ K = M \ K := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun hx => ⟨⟨hx.1, fun h' => hx.2 (h h')⟩, hx.2⟩⟩
  have hu := card_sdiff_add_card_inter (M \ H) K
  rw [hs] at hu
  rw [he]
  omega

private theorem more_steps {h : ℕ → ℕ} (hh : ∀ D, B ≤ D → D ≤ h D)
    {D : ℕ} (hd : B ≤ D) {j k : ℕ} (hjk : j ≤ k) :
    (step h)^[j] D ≤ (step h)^[k] D := by
  suffices hu : ∀ n, B ≤ (step h)^[n] D ∧ (step h)^[n] D ≤ (step h)^[n+1] D from
    monotone_nat_of_le_succ (f := fun n => (step h)^[n] D) (fun n => (hu n).2) hjk
  intro n
  induction n with
  | zero =>
    change B ≤ D ∧ D ≤ step h D
    exact ⟨hd, by unfold step; have := hh D hd; omega⟩
  | succ n ih =>
    have hb := ih.1.trans ih.2
    refine ⟨hb, ?_⟩
    rw [Function.iterate_succ_apply' (step h) (n+1)]
    change (step h)^[n+1] D ≤ 4 * h ((step h)^[n+1] D) + 4
    have := hh _ hb
    omega

theorem stopping (hrows : Rows) (htune : Tune) (hB : 1000 ≤ B)
    (hs : Stage d t B H p w q r) (hg : Generates d t H F q)
    (h : ℕ → ℕ) (hh : ∀ D, B ≤ D → D ≤ h D)
    (run : ∀ (D : ℕ) (p' q' r' : Cube ι → ℝ) (P : Cube ι → Prop)
        (Y : Frame H F w D P),
      B+3 ≤ D → Tuned d t B D H Y.S p' (mask w P) q' r' →
      Generates d t H F q' → Test d p' (mask w P) (h D))
    {k : ℕ} (hk : Ready H F w (B+3) k) : Test d p w (after h B k) := by
  suffices loop : ∀ k D, B+3 ≤ D → Ready H F w D k →
      Test d p w ((step h)^[k+1] D) from loop k _ le_rfl hk
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D hD ready
    have hd := hh D (by omega)
    have hnext : D ≤ step h D := by unfold step; omega
    rcases hrows ι H F w D (step h D) k hnext ready with yes | ⟨j,hj,hready⟩
    · let Y := Classical.choice yes
      have hsmall := loss_keep H w (step h D)
      have hsmall' := hsmall.trans (smaller (show 4*D+4 ≤ step h D by unfold step; omega))
      obtain ⟨p',q',r',he,hnew,gen⟩ :=
        htune ι d t B D H F p w q r _ Y.S hB hD hs hg Y.good hsmall'
      have ht := (run D p' q' r' _ Y hD hnew gen).transfer he
      apply (ht.restore hs.weights hsmall).mono
      have h1 : h D + 1 ≤ (step h)^[1] D := by rw [Function.iterate_one]; unfold step; omega
      exact h1.trans (more_steps hh (by omega) (by omega))
    · have ht := ih j hj (step h D) (hD.trans hnext) hready
      rw [Function.iterate_succ_apply]
      exact ht.mono (more_steps hh (by omega) (by omega))

end
end Chow.Deg
