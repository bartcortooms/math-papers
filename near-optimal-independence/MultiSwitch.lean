import MultiSegment
import MultiTrace

/-!
Shared switching. Whenever the common tree cannot stop, query every
coordinate on a long individual path. One of the actual assignments
preserves the obstruction with the remaining budget. The individual
path and the actual assignment are allowed to be different.
-/
open private CircuitTransfer.Scan.restrict_after from TransferSwitch
namespace CircuitTransfer
noncomputable section
open Finset Witness DL.Switch
namespace Multi
variable {α : Type} [DecidableEq α] {l : List (Fn α)} {w r : ℕ}

private theorem queries {d : ℕ} (A : Finset α) (x : Bits α) (S : Finset α)
    (sub : A ⊆ S)
    (child : ∀ y : Bits α, (∀ j, j ∉ S → y j = x j) → Common l r y (S \ A) d) :
    Common l r x S (A.card + d) := by
  induction A using Finset.induction_on generalizing x S with
  | empty => simpa using child x (fun _ _ => rfl)
  | @insert i A hi ih =>
    have his : i ∈ S := sub (mem_insert_self _ _)
    rw [card_insert_of_notMem hi, Nat.succ_add]
    apply Common.query i his
    intro v
    apply ih
    · intro j hj
      exact mem_erase.mpr ⟨fun h => hi (h ▸ hj), sub (mem_insert_of_mem hj)⟩
    · intro y hy
      rw [erase_sdiff_comm, ← sdiff_insert]
      apply child
      intro j hj
      have hne : j ≠ i := fun e => hj (e.symm ▸ his)
      simpa [setBit,hne] using hy j (fun h => hj (mem_erase.mp h).2)

variable [Fintype α] {m : Fin l.length → ℕ} {R : ∀ i, DL.Rules α (m i) w}
    {hw : 1 ≤ w}

private theorem long_trace (hl : l.length ≤ 2^r)
    (path : ∀ i : Fin l.length, ∀ (x : Bits α) (S : Finset α) (r : ℕ),
      ¬ Easy (l.get i) x S r →
        ∃ e t, Enc (R i) hw (Scan.restriction x S) e t ∧ r < t.length)
    (x : Bits α) (S : Finset α) (t : ℕ) (hard : ¬ Common l r x S t) :
    ∃ z u, Trace R hw (Scan.restriction x S) z u ∧ t < u.length := by
  classical
  induction t using Nat.strong_induction_on generalizing x S
  rename_i t ih
  have someHard : ∃ i : Fin l.length, ¬ Easy (l.get i) x S r := by
    by_contra! h
    apply hard
    apply Common.leaf
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact h i
  obtain ⟨i,hi⟩ := someHard
  obtain ⟨e,c,hc,hc'⟩ := path i x S r hi
  obtain ⟨A,hA,hchange,hout⟩ := hc.starSet
  have sub : A ⊆ S := by
    intro j hj
    by_contra hn
    have := (hchange j hj).1
    simp [Scan.restriction,hn] at this
  have fit : Fintype.card (Fin l.length) ≤ 2^c.length := by
    rw [Fintype.card_fin]
    exact hl.trans (pow_le_pow_right₀ (by decide) hc'.le)
  have tail : ∃ (y : Bits α) (z : DL.Res α) (u : Code (8*w)),
      Trace R hw (DL.override (Scan.restriction x S) A y) z u ∧ t < c.length + u.length := by
    by_cases large : t < A.card
    · exact ⟨x,_,[],Trace.done _,by rw [← hA]; simpa using large⟩
    have fail : ∃ y : Bits α, (∀ j, j ∉ S → y j = x j) ∧ ¬ Common l r y (S \ A) (t-A.card) := by
      by_contra! h
      apply hard
      have := queries A x S sub h
      rwa [Nat.add_sub_of_le (le_of_not_gt large)] at this
    obtain ⟨y,hy,hy'⟩ := fail
    obtain ⟨z,u,hzu,hu⟩ := ih (t-A.card) (by omega) y _ hy'
    rw [CircuitTransfer.Scan.restrict_after x y S A hy] at hzu
    exact ⟨y,z,u,hzu,by omega⟩
  obtain ⟨y,z,u,hzu,hu⟩ := tail
  obtain ⟨f,hf⟩ := prepend i A y (by omega) fit hA hchange hout hc hzu
  exact ⟨f,_,hf,by simpa only [List.length_append,pack_length] using hu⟩


private theorem moment (E : DL.Res α → DL.Res α) (C : DL.Res α → Code (8*w))
    (h : ∀ s, Trace R hw s (E s) (C s)) :
    (∑ s, DL.rlaw (multiP w) (fun _ => 1/2) s * (2:ℝ)^(C s).length) ≤ 2 := by
  let p := fun _ : α => (1/2 : ℝ)
  have hp (j : α) : 0 < p j ∧ p j < 1 := by norm_num [p]
  have hw' : 1 ≤ 8*w := by omega
  rw [show multiP w = 1/(128*((8*w:ℕ):ℝ)) from by unfold multiP; push_cast; ring]
  apply DL.aggregate hw' p hp E C _ (fun _ => rfl)
  · intro s t he ht
    exact (h s).unique (h t) he ht
  · intro s
    obtain ⟨A,hc,hfix,hout⟩ := (h s).stars
    rw [← hc]
    exact DL.rlaw_le_fixed hw' p hp s (E s) A hfix hout

end Multi

open Multi in
theorem multi_switch : MultiSwitch := by
  classical
  intro α _ _ l w r hw _hr hl hz t
  have avail (i : Fin l.length) := segment hw (hz (l.get i) (List.get_mem l i))
  choose m R path using avail
  have codes (s : DL.Res α) : ∃ z u, Trace R hw s z u ∧
      ∀ x S, Scan.restriction x S = s → ¬ Common l r x S t → t < u.length := by
    by_cases bh : ∃ x S, Scan.restriction x S = s ∧ ¬ Common l r x S t
    · obtain ⟨x,S,rfl,hard⟩ := bh
      obtain ⟨z,u,hzu,hu⟩ := long_trace hl path x S t hard
      exact ⟨z,u,hzu,fun _ _ _ _ => hu⟩
    · exact ⟨s,[],Trace.done _,fun x S he hn => (bh ⟨x,S,he,hn⟩).elim⟩
  choose E C spec using codes
  let g := fun s => (2:ℝ)^(C s).length * (1/2:ℝ)^t
  have point (x : Bits α) (S : Finset α) :
      manyBad l r t x S ≤ g (Scan.restriction x S) := by
    by_cases h : Common l r x S t
    · rw [manyBad,if_pos h]
      unfold g
      positivity
    rw [manyBad,if_neg h]
    have big := (spec _).2 x S rfl h
    calc
      (1:ℝ) = 2^t * (1/2:ℝ)^t := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) big.le)
        (by positivity)
  have cap : multiP w ≤ 1 := by
    have low : (1:ℝ) ≤ w := by exact_mod_cast hw
    unfold multiP
    exact (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ ∑ x, fair α * ∑ S, mask (multiP w) S * g (Scan.restriction x S) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (fair_nn α)
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point x S)
        (mask_nn (by unfold multiP; positivity) cap S)
    _ = ∑ s, DL.rlaw (multiP w) (fun _ => 1/2) s * g s := Scan.expectation _ g
    _ ≤ _ := by
      simp only [g, ← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (Multi.moment E C (fun s => (spec s).1)) (by positivity)

#print axioms multi_switch
end
end CircuitTransfer
