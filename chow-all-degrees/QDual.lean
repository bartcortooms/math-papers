import QShortTarget
import ChowCounting
import SharpHadamard
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Factor the integral pairing through a basis of the row lattice.
The coordinates on both sides are integral. The kernel of the real
evaluation map records precisely the fibers lost under projection. -/
namespace Chow.Q
noncomputable section
open Finset Matrix
open scoped Matrix Classical

namespace DualProof

variable {d n : ℕ} {N : Submodule ℤ (Vec d)}

private def coords (b : Module.Basis (Fin n) ℤ N) (y : Vec d) : Vec n :=
  if hy : y ∈ N then b.equivFun ⟨y, hy⟩ else 0

private def rows (b : Module.Basis (Fin n) ℤ N) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i => realVec (b i).val

private def values (b : Module.Basis (Fin n) ℤ N) (x : Vec d) : Vec n :=
  fun i => ∑ j, (b i).val j * x j

private theorem values_real (b : Module.Basis (Fin n) ℤ N) (x : Vec d) :
    realVec (values b x) = rows b *ᵥ realVec x := by
  funext i
  simp only [values, realVec, rows, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul]

private theorem coords_eval (b : Module.Basis (Fin n) ℤ N) (y : Vec d) (hy : y ∈ N)
    (v : Row d) : eval (coords b y) (rows b *ᵥ v) = eval y v := by
  have hc (j : Fin d) : ∑ i, coords b y i * (b i).val j = y j := by
    have h := congrFun (congrArg N.subtype (b.sum_equivFun ⟨y, hy⟩)) j
    simp only [coords, dif_pos hy, map_sum, map_smul, Submodule.subtype_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  simp only [eval, rows, mulVec, dotProduct, of_apply, realVec, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul, ← hc j, Int.cast_sum]
  simp only [Int.cast_mul]

/-- Elementary coordinate functionals on the ambient integer lattice
realize arbitrary real values on the Smith basis of its submodule. -/
private theorem rows_surj (s : Module.Basis.SmithNormalForm N (Fin d) n) :
    Function.Surjective (Matrix.toLin' (rows s.bN)) := by
  let e := Pi.basisFun ℤ (Fin d)
  let c (i : Fin n) : Row d := fun j => (s.bM.repr (e j) (s.f i) : ℝ)
  have hc (i : Fin n) (x : Vec d) :
      eval x (c i) = (s.bM.repr x (s.f i) : ℝ) := by
    have h := s.bM.sum_repr_mul_repr e x (s.f i)
    rw [← h, Int.cast_sum]
    exact sum_congr rfl fun j _ => by
      simp only [e, Pi.basisFun_repr, Int.cast_mul, c, mul_comm]
  have ha (j : Fin n) : (s.a j : ℝ) ≠ 0 := by
    have hn : s.a j ≠ 0 := by
      intro hj
      apply s.bN.ne_zero j
      apply Subtype.ext
      rw [s.snf, hj, zero_smul]
      rfl
    exact_mod_cast hn
  have hm (i j : Fin n) :
      Matrix.toLin' (rows s.bN) (c i) j = if j = i then (s.a j : ℝ) else 0 := by
    change eval (s.bN j).val (c i) = _
    rw [hc, s.snf, map_smul, Finsupp.smul_apply, smul_eq_mul, s.bM.repr_self_apply]
    simp [EmbeddingLike.apply_eq_iff_eq]
  intro v
  refine ⟨∑ i, (v i / (s.a i : ℝ)) • c i, ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hm, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, if_true, div_mul_cancel₀ _ (ha j)]

private theorem kernel_rows (E : Finset (Vec d))
    (b : Module.Basis (Fin n) ℤ (Submodule.span ℤ (E : Set (Vec d)))) :
    LinearMap.ker (Matrix.toLin' (rows b)) = ann E := by
  ext v
  change rows b *ᵥ v = 0 ↔ ∀ y ∈ E, eval y v = 0
  constructor
  · intro h y hy
    rw [← coords_eval b y (Submodule.subset_span hy), h]
    simp [eval]
  · intro h
    have hv (y : Vec d) (hy : y ∈ Submodule.span ℤ (E : Set (Vec d))) : eval y v = 0 := by
      induction hy using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => simp [eval]
      | add y z _ _ h₁ h₂ =>
        simp only [eval, Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib] at *
        rw [h₁, h₂, add_zero]
      | smul a y _ ih =>
        simp only [eval, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
          ← mul_sum] at *
        rw [ih, mul_zero]
    exact funext fun i => hv (b i).val (b i).property

private theorem values_spans (b : Module.Basis (Fin n) ℤ N)
    (hs : Function.Surjective (Matrix.toLin' (rows b)))
    (F : Finset (Vec d)) (hF : spans F) : spans (F.image (values b)) := by
  intro v hv
  have hzero : v ᵥ* rows b = 0 := by
    apply hF
    intro x hx
    have h := hv (values b x) (mem_image_of_mem _ hx)
    change realVec (values b x) ⬝ᵥ v = 0 at h
    rw [values_real, dotProduct_comm, dotProduct_mulVec, dotProduct_comm] at h
    exact h
  obtain ⟨x, hx⟩ := hs v
  change rows b *ᵥ x = v at hx
  have hdot : v ⬝ᵥ v = 0 := by
    calc
      _ = v ⬝ᵥ rows b *ᵥ x := by rw [hx]
      _ = 0 := by rw [dotProduct_mulVec, hzero, zero_dotProduct]
  have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => mul_self_nonneg (v i))).mp hdot
  exact funext fun i => mul_self_eq_zero.mp (he i (mem_univ i))

private theorem coords_spans (E : Finset (Vec d))
    (b : Module.Basis (Fin n) ℤ (Submodule.span ℤ (E : Set (Vec d))))
    (hs : Function.Surjective (Matrix.toLin' (rows b))) :
    spans (E.image (coords b)) := by
  intro v hv
  obtain ⟨w, rfl⟩ := hs v
  apply LinearMap.mem_ker.mp
  rw [kernel_rows]
  intro y hy
  rw [← coords_eval b y (Submodule.subset_span hy)]
  exact hv _ (mem_image_of_mem _ hy)

private theorem coords_card (E : Finset (Vec d))
    (b : Module.Basis (Fin n) ℤ (Submodule.span ℤ (E : Set (Vec d)))) :
    (E.image (coords b)).card = E.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hx' : x ∈ Submodule.span ℤ (E : Set (Vec d)) := Submodule.subset_span hx
  have hy' : y ∈ Submodule.span ℤ (E : Set (Vec d)) := Submodule.subset_span hy
  simp only [coords, dif_pos hx', dif_pos hy'] at he
  exact congrArg Subtype.val (b.equivFun.injective he)

private theorem rank_eq (E : Finset (Vec d))
    (b : Module.Basis (Fin n) ℤ (Submodule.span ℤ (E : Set (Vec d))))
    (hs : Function.Surjective (Matrix.toLin' (rows b))) :
    n + Module.finrank ℝ (ann E) = d := by
  have h := (Matrix.toLin' (rows b)).finrank_range_add_finrank_ker
  rw [kernel_rows, LinearMap.range_eq_top.mpr hs, finrank_top] at h
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

private theorem large_fiber (F : Finset (Vec d)) (hF : F.Nonempty) (f : Vec d → Vec n) :
    ∃ G : Finset (Vec d), G.Nonempty ∧ G ⊆ F ∧
      (∀ x ∈ G, ∀ z ∈ G, f x = f z) ∧
      (F.card : ℝ) ≤ G.card * ((F.image f).card : ℝ) := by
  let X (y : Vec n) := F.filter fun x => f x = y
  obtain ⟨y, hy, hm⟩ := exists_max_image (F.image f) (fun y => (X y).card) (hF.image f)
  refine ⟨X y, ?_, filter_subset _ _, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro x hx z hz
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
  · have h : F.card ≤ (X y).card * (F.image f).card := by
      calc
        F.card = ∑ z ∈ F.image f, (X z).card := card_eq_sum_card_image f F
        _ ≤ ∑ _z ∈ F.image f, (X y).card := sum_le_sum hm
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast h

private theorem det_bound (B : Matrix (Fin n) (Fin n) ℝ) (A : ℝ)
    (ha : 1 ≤ A) (h : ∀ i j, |B i j| ≤ A) :
    |B.det| ≤ (((n:ℝ) + 1) * A)^n := by
  have hs : B.det^2 ≤ ((((n:ℝ) + 1) * A)^n)^2 := by
    calc
      _ ≤ ∏ i, ∑ j, (B i j)^2 := Chow.Sharp.hadamard _ B
      _ ≤ ∏ _i : Fin n, (((n:ℝ)+1) * A)^2 := by
        apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        intro i _
        calc
          _ ≤ ∑ _j : Fin n, A^2 := sum_le_sum fun j _ => sq_le_sq.mpr
            ((h i j).trans (le_abs_self _))
          _ = (n:ℝ) * A^2 := by simp
          _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ)]) (sq_nonneg _)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, pow_right_comm]
  have hA : 0 ≤ A := le_trans zero_le_one ha
  exact (sq_le_sq.mp hs).trans_eq (abs_of_nonneg (by positivity))

private theorem pair_count (U V : Finset (Vec n)) (hU : spans U) (hV : spans V)
    (A : ℝ) (ha : 1 ≤ A) (h : ∀ y ∈ U, ∀ x ∈ V, |eval y (realVec x)| ≤ A) :
    (V.card:ℝ) * U.card ≤ (9*((n:ℝ)+1)*A)^n := by
  obtain ⟨H, hH, _, hu⟩ := Chow.counting n U hU
  obtain ⟨K, hK, _, hv⟩ := Chow.counting n V hV
  let B := (H * Kᵀ).map (fun z => (z:ℝ))
  have hb (i j : Fin n) : |B i j| ≤ A := by
    simpa only [B, map_apply, Matrix.mul_apply, transpose_apply, Int.cast_sum, Int.cast_mul,
      realVec, eval] using h _ (hH i) _ (hK j)
  have hd : B.det = detR H * detR K := by
    unfold B
    rw [← Int.cast_det, det_mul, det_transpose, Int.cast_mul]
    rfl
  calc
    _ ≤ 3^n * |detR K| * (3^n * |detR H|) :=
      mul_le_mul hv hu (by positivity) (by positivity)
    _ = (9:ℝ)^n * |B.det| := by
      rw [hd, abs_mul, show (9:ℝ) = 3*3 by norm_num, mul_pow]
      ring
    _ ≤ (9:ℝ)^n * (((n:ℝ)+1)*A)^n :=
      mul_le_mul_of_nonneg_left (det_bound B A ha hb) (by positivity)
    _ = _ := by rw [← mul_pow, mul_assoc]

end DualProof

open DualProof in
theorem dual : Dual := by
  intro d E F A ha hF _ hs h
  obtain ⟨n, s⟩ := (Submodule.span ℤ (E : Set (Vec d))).smithNormalForm (Pi.basisFun ℤ (Fin d))
  let b := s.bN
  have hsurj := rows_surj s
  have hr := rank_eq E b hsurj
  have hn : n ≤ d := by omega
  have hcount : ((F.image (values b)).card : ℝ) * E.card ≤ (9*((n:ℝ)+1)*A)^n := by
    rw [← coords_card E b]
    apply pair_count _ _ (coords_spans E b hsurj) (values_spans b hsurj F hs) _ ha
    intro y hy x hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    rw [values_real, coords_eval b _ (Submodule.subset_span hy')]
    exact h y' hy' x' hx'
  obtain ⟨G, hG, hsub, hf, hcard⟩ := large_fiber F hF (values b)
  refine ⟨G, hG, hsub, ?_, ?_⟩
  · intro x hx z hz
    rw [← kernel_rows E b]
    apply LinearMap.mem_ker.mpr
    have he := congrArg realVec (hf x hx z hz)
    rw [values_real, values_real] at he
    have hsub' : realVec (x-z) = realVec x - realVec z := by
      ext i
      simp [realVec]
    rw [hsub', map_sub]
    exact sub_eq_zero.mpr he
  · rw [show d - Module.finrank ℝ (ann E) = n by omega]
    have hA : 0 ≤ A := le_trans zero_le_one ha
    have hle : 9*((n:ℝ)+1)*A ≤ 10*((d:ℝ)+1)*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      have : (n:ℝ) ≤ d := by exact_mod_cast hn
      linarith
    calc
      _ ≤ (G.card:ℝ) * (F.image (values b)).card * E.card :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := mul_assoc _ _ _
      _ ≤ (G.card:ℝ) * (9*((n:ℝ)+1)*A)^n :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)

#print axioms Chow.Q.dual
end
end Chow.Q
