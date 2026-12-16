import DTailTarget
import QVectorScalar
import ExactMoment

/-! A random sign direction retains a constant fraction of the clipped
row energy in expectation. We pay for the directions on which the average
squared projection of the good pairs is too large using that same average. -/
namespace Chow.Deg
noncomputable section
open Finset
open Chow.Q.VectorProof (diff scalar)
open scoped Classical
namespace ColumnProof

/-- A quadratic minorant for the clipped projected energy, after
multiplication by the squared energy of the original row. -/
private lemma clip (E m u : ℝ) (hm : 0 ≤ m) (hmE : m ≤ E) (hu : 0 ≤ u) :
    m * (6 * E * u - u^2) ≤ 9 * E^2 * min u m := by
  rcases le_total u m with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg hm (sq_nonneg u),
      mul_le_mul_of_nonneg_right hmE (mul_nonneg (hm.trans hmE) hu),
      mul_nonneg (sq_nonneg E) hu]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg hm (sq_nonneg (u - 3*E))]

private lemma combine {α : Type} [Fintype α] [Nonempty α]
    (q H : α → ℝ) (W K D : ℝ) (hw : 0 ≤ W) (hk : 0 < K) (hd : 0 ≤ D)
    (hu : ∀ g, q g ≤ W) (hn : ∀ g, 0 ≤ H g)
    (hq : (Fintype.card α:ℝ) * W ≤ 3 * ∑ g, q g)
    (hh : (∑ g, H g) ≤ (Fintype.card α:ℝ) * K)
    (small : ∀ g, H g ≤ 6*K → q g ≤ D) :
    W ≤ 6*D := by
  have point (g) : 6*K * q g ≤ 6*K * D + W * H g := by
    rcases le_total (H g) (6*K) with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (small g h) (by positivity))
        (mul_nonneg hw (hn g))
    · rw [mul_comm (6*K) (q g)]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul (hu g) h (by positivity) hw)
  have hs := sum_le_sum (s := univ) (fun g _ => point g)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card α:ℝ) * K)
  linarith only [hs,mul_le_mul_of_nonneg_left hh hw,mul_le_mul_of_nonneg_left hq hk.le]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma moment (a : ι → ℝ) (m : ℝ) (hm : 0 ≤ m) (hmE : m ≤ energy a) :
    (Fintype.card (Cube ι):ℝ) * m ≤ 3 * ∑ g, min ((lin a g)^2) m := by
  rcases (hm.trans hmE).eq_or_lt with he|he
  · have h : m = 0 := le_antisymm (hmE.trans_eq he.symm) hm
    simp [h, min_eq_right (sq_nonneg _)]
  have hs := sum_le_sum (s := univ)
    (fun g _ => clip (energy a) m ((lin a g)^2) hm hmE (sq_nonneg _))
  have hs2 : (∑ g, (lin a g)^2) = (Fintype.card (Cube ι):ℝ) * energy a := by
    simpa only [sq] using AntiProof.second a
  have hs4 := (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Cube ι))).mp
    (Exact.fourth ι a)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,hs2,← mul_sum] at hs
  simp only [← pow_mul, show 2*2 = 4 by decide] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  linarith only [hs,mul_le_mul_of_nonneg_left hs4 hm]

private def restrictTo (J : Finset ι) (v : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ J then v i else 0

private lemma restricted_energy (J : Finset ι) (a : ι → ℝ) :
    energy (restrictTo J a) = ∑ j ∈ J, (a j)^2 := by
  simp [energy,restrictTo,ite_pow]

private lemma projected (A : ι → Finset ι → ℝ) (J : Finset (Finset ι))
    (g : Cube (Finset ι)) (z : Cube ι × Cube ι) :
    diff (fun i => lin (restrictTo J (A i)) g) z = lin (restrictTo J (diffCol A z)) g := by
  have h (v : Finset ι → ℝ) : lin (restrictTo J v) g = ∑ j ∈ J, v j * bit (g j) := by
    simp [lin,restrictTo,ite_mul]
  simp only [diff,h,diffCol,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ColumnProof

open ColumnProof in
theorem vector_bound : Vector := by
  intro ι _ _ R A J G hR hG hgood
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hcard : (0:ℝ) < G.card := by
    have hh := lt_of_lt_of_le (by positivity : (0:ℝ) < (Fintype.card (Cube ι):ℝ)^2) hG
    exact pos_of_mul_pos_right hh (by positivity)
  let a := fun i => restrictTo J (A i)
  let m := fun i => min (energy (a i)) (R:ℝ)
  let b := fun (g : Cube (Finset ι)) i => lin (a i) g
  let q := fun g => ∑ i, min ((b g i)^2) (m i)
  let H := fun g => ∑ z ∈ G, (diff (b g) z)^2
  have hm (i) : 0 ≤ m i := le_min (sum_nonneg fun _ _ => sq_nonneg _) hR'.le
  have hq : (Fintype.card (Cube (Finset ι)):ℝ) * (∑ i, m i) ≤ 3 * ∑ g, q g := by
    unfold q
    rw [sum_comm (s := (univ : Finset (Cube (Finset ι)))),mul_sum,mul_sum]
    exact sum_le_sum fun i _ => moment (a i) (m i) (hm i) (min_le_left _ _)
  have hh : (∑ g, H g) ≤ (Fintype.card (Cube (Finset ι)):ℝ) * (G.card * (R:ℝ)) := by
    unfold H
    rw [sum_comm]
    calc
      _ ≤ ∑ _z ∈ G, (Fintype.card (Cube (Finset ι)):ℝ) * R := by
        refine sum_le_sum fun z hz => ?_
        simp only [b,a,projected,sq,AntiProof.second,restricted_energy]
        simpa only [sq] using mul_le_mul_of_nonneg_left (hgood z hz)
          (Nat.cast_nonneg (α := ℝ) (Fintype.card (Cube (Finset ι))))
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have bound : (∑ i, m i) ≤ 6 * (3072 * (R:ℝ)^3) :=
    combine q H _ _ _ (sum_nonneg fun _ _ => hm _) (by positivity) (by positivity)
      (fun _ => sum_le_sum fun _ _ => min_le_right _ _)
      (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hq hh
      (fun g h => scalar (b g) m G R hR' (fun _ => min_le_right _ _) hG h)
  simp only [m,a,restricted_energy] at bound
  refine bound.trans ?_
  have hd : (18432:ℝ) ≤ R := by exact_mod_cast (show 18432 ≤ R by omega)
  linarith only [mul_le_mul_of_nonneg_right hd (pow_nonneg hR'.le 3)]

#print axioms vector_bound
end
end Chow.Deg
