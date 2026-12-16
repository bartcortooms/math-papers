import DRowsBasis
import DPoly
import QIsolRows

/-! Bounded integral interpolation on a span of sign-character rows.
The row set either covers the next threshold or gains a new row there. -/
namespace Chow.Deg
noncomputable section
open Finset
open scoped Classical
namespace RowsProof

variable {ι : Type} {F : Finset (Finset ι)} {S : Finset (Cube ι)}

private def row (F : Finset (Finset ι)) (x : Cube ι) (j : F) : ℤ :=
  ∏ k ∈ j.val, zi (x k)

private theorem row_cast (x : Cube ι) (j : F) :
    (row F x j : ℝ) = chi j x := by
  simp [row, chi, bit]

private theorem row_abs (x : Cube ι) (j : F) : |(row F x j : ℝ)| = 1 := by
  rw [row_cast, chi, abs_prod]
  refine prod_eq_one fun k _ => ?_
  cases h : x k <;> simp [bit, zi]

private def num (c : ↥F → ℤ) (x : Cube ι) : ℤ := c ⬝ᵥ row F x

private theorem num_cast (c : ↥F → ℤ) (x : Cube ι) :
    (num c x : ℝ) = form F (fun j => (c j : ℝ)) x := by
  simp only [num, dotProduct, Int.cast_sum, Int.cast_mul, row_cast, form]

private theorem isolate_aux {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (u : β → α → ℤ) (hu : ∀ i j, |(u i j : ℝ)| = 1) (i : β)
    (a : α → ℝ) (ha : (∑ j, (u i j : ℝ) * a j) ≠ 0)
    (hz : ∀ z, z ≠ i → (∑ j, (u z j : ℝ) * a j) = 0) :
    ∃ c : α → ℤ, (∀ j, |(c j : ℝ)| ≤ (Fintype.card α).factorial) ∧
      c ⬝ᵥ u i ≠ 0 ∧ ∀ z, z ≠ i → c ⬝ᵥ u z = 0 := by
  let E := (univ.erase i).image u
  have he (v) (hv : v ∈ E) : |∑ j, (v j : ℝ) * a j| ≤ 0 := by
    obtain ⟨z, h, rfl⟩ := mem_image.mp hv
    rw [hz z (mem_erase.mp h).1, abs_zero]
  obtain ⟨c, hc, hne, hzero⟩ :=
    Q.isolate_rows E (u i) (fun _ => 1) a 0 le_rfl (fun _ => le_rfl)
      (by
        intro v hv j
        obtain ⟨z, _, rfl⟩ := mem_image.mp hv
        exact (hu z j).le)
      (fun j => (hu i j).le) he
      (by rw [mul_zero]; exact abs_pos.mpr ha)
  refine ⟨c, by simpa using hc, hne, ?_⟩
  intro z hzi
  exact hzero _ (mem_image.mpr ⟨z, mem_erase.mpr ⟨hzi, mem_univ _⟩, rfl⟩)

private theorem isolate (hS : freeRows F S) (i : S) :
    ∃ c : ↥F → ℤ, (∀ j, |(c j : ℝ)| ≤ F.card.factorial) ∧ num c i ≠ 0 ∧
      ∀ z : S, z ≠ i → num c z = 0 := by
  obtain ⟨a, ha, hz⟩ := hS i i.property
  have hr (z : S) : (∑ j, (row F z j : ℝ) * a j) = form F a z :=
    sum_congr rfl fun j _ => by rw [row_cast, mul_comm]
  obtain ⟨c, hc, hne, hzero⟩ := isolate_aux (fun z : S => row F z)
    (fun z j => row_abs z.val j) i a (by rw [hr]; exact ha)
    (fun z hzi => (hr z).trans (hz z.val z.property (fun e => hzi (Subtype.ext e))))
  exact ⟨c, by simpa only [Fintype.card_coe] using hc, hne, hzero⟩

private theorem factorial_bound (r : ℕ) : (r:ℝ) * r.factorial ≤ rangeBound r := by
  have h : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hf : (r.factorial : ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  calc
    _ ≤ 2^r * ((2:ℝ)^r)^r := mul_le_mul h
      (hf.trans (pow_le_pow_left₀ (by positivity) h _)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, rangeBound]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

private theorem num_bound (c : ↥F → ℤ) (hc : ∀ j, |(c j : ℝ)| ≤ F.card.factorial)
    (x : Cube ι) : |(num c x : ℝ)| ≤ rangeBound F.card := by
  simp only [num, dotProduct, Int.cast_sum, Int.cast_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : F, (F.card.factorial:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, row_abs, mul_one]
      exact hc j
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
      exact factorial_bound _

private theorem num_poly (c : ↥F → ℤ) (s : ℕ) (hs : ∀ M ∈ F, M.card ≤ s) :
    Poly s (fun x => (num c x : ℝ)) := by
  simp only [num_cast, form]
  exact Poly.sum (ι := ι) (d := s) univ (fun j : F => fun x => (c j : ℝ) * chi j.val x)
    (fun j _ => Poly.scale (c j : ℝ) (Poly.term j.val (hs _ j.property)))

variable [Fintype ι] [DecidableEq ι] {H : Finset ι} {w : Cube ι → ℝ} {D : ℕ}

theorem make_frame {P : Cube ι → Prop} (hS : freeRows F S)
    (hg : ∀ x ∈ S, err D ≤ cond H w x) (hh : ∀ x, P x → hull F S x) :
    Nonempty (Frame H F w D P) := by
  choose c hc hne hz using isolate hS
  let a (i : S) (j : F) := (c i j : ℝ)
  have hd (i : S) : form F (a i) i ≠ 0 := by
    unfold a
    rw [← num_cast]
    exact_mod_cast hne i
  have hzero (i z : S) (h : z ≠ i) : form F (a i) z = 0 := by
    unfold a
    rw [← num_cast, hz i z h, Int.cast_zero]
  refine ⟨⟨S, count hS, hg, fun i => num (c i), fun i => form F (a i) i,
    ?_, fun i => num_bound (c i) (hc i), fun s hs i => num_poly _ s hs, ?_⟩⟩
  · intro i
    have hpos := abs_pos.mpr (hne i)
    change 1 ≤ |form F (a i) i|
    unfold a
    rw [← num_cast]
    exact_mod_cast (show 1 ≤ |num (c i) i| by omega)
  · intro x hx M hm
    simp only [num_cast]
    exact interpolate a hd hzero (hh x hx) M hm

end RowsProof
open RowsProof

theorem rows : Rows := by
  intro ι _ _ H F w D D' k hD h
  obtain ⟨S, hS, hc, hg⟩ := h
  by_cases hh : ∀ x, keep H w D' x → hull F S x
  · exact Or.inl (make_frame hS hg hh)
  push_neg at hh
  obtain ⟨x, hx, hout⟩ := hh
  have he := extend hS hout
  have hn := card_insert_of_notMem (outside hout)
  have hle := count he
  refine Or.inr ⟨k-1, by omega, insert x S, he, by omega, ?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact hx
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hD)).trans (hg z hz)

theorem full_rows : FullRows := by
  intro ι _ _ H F w D h
  obtain ⟨S, hS, hc, hg⟩ := h
  refine make_frame hS hg fun x _ => ?_
  by_contra hout
  have h := count (extend hS hout)
  rw [card_insert_of_notMem (outside hout)] at h
  omega

#print axioms Chow.Deg.rows
#print axioms Chow.Deg.full_rows

end
end Chow.Deg
