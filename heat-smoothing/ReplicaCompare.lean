import ReplicaGap
import ReplicaProject

/-!
# A lower bound for the product pairing

In the product version of `heat.tex` §4, the estimate (8) (`near`) and
the projection error together give a lower bound for the pairing tested
in §3 (6) (`decay`). First average over marked blocks on one selector cube,
then over the sample arrays from `products.md` §1. The factor `15/16` comes
from the scaled Young inequality in `ReplicaGap`.
-/

namespace HeatCube.Replicas
open Finset
noncomputable section
variable {Ω ι : Type*} {n m : ℕ} {p : ℝ} {M : Model Ω n m p}

/-- Product auxiliary for §4 (8) (`near`), using §2 (5) (`gen`).
Average the restricted comparison over independent marks of probability
`δ` and express both resulting pairings by their block Walsh multipliers. -/
lemma blockGap (hp : 2 ≤ p) (f g : Point n → ℝ) (B : Fin n → Fin m)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    let H := fun x => signedPower (p/2) (f x)
    let h := fun x => signedPower (2-2/p) (g x)
    (61/64)*moment p f ≤ (∑ S, coeff f S * coeff h S * (1-δ)^(S.image B).card) +
      2*(moment p f - ∑ S, coeff H S * coeff H S * (1-δ)^(S.image B).card) +
      (1/64)*mean (fun x => g x ^ 2) + 128*mean (fun x => (H x - g x)^2) := by
  intro H h
  have hMarked := sum_le_sum (s := (univ : Finset (Finset (Fin m)))) fun T _ =>
    mul_le_mul_of_nonneg_left (restGap hp f g (markSet B T)) (wδ_nonneg h0 h1 T)
  simp only [mul_add, sum_add_distrib, mul_left_comm (wδ δ _) (2:ℝ), ← mul_sum,
    mul_sub, sum_sub_distrib, ← sum_mul, sum_w, one_mul, restId] at hMarked
  rw [mul_sub 2]; exact hMarked

/-- Product extension of the lower estimate in §4, proof of (3) (`energy`).
After averaging over arrays, (8) (`near`) costs at most twice `δ` times
the energy. The bound on the squared norm of `g` absorbs another `1/64`
of the moment, leaving only the squared projection error to estimate. -/
theorem testLower (hp : 2 ≤ p) {f g : ArrayFn Ω n} (hf : f ∈ M.P) (hg : g ∈ M.H)
    (hg2 : dot M.law g g ≤ M.law.avg (fun a => moment p (f a)))
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    let H := fun a x => signedPower (p/2) (f a x)
    let h := fun a x => signedPower (2-2/p) (g a x)
    (15/16)*M.law.avg (fun a => moment p (f a)) ≤ levelPair M.law M.block f h (1-δ) +
      2*δ*energyAt M H + 128*dot M.law (H-g) (H-g) := by
  intro H h
  have hH : H ∈ M.H := M.half f hf
  have hh : h ∈ M.Q := M.dual g hg
  -- Check the domain of every term before using positivity of the sample average.
  have hAveraged := avMono (dMul (61/64) (dMom hf))
    (dAdd (dAdd (dAdd (dPair (M.pq f hf h hh) M.block (1-δ))
      (dMul 2 (dSub (dMom hf) (dPair (M.hh H hH H hH) M.block (1-δ)))))
      (dMul (1/64) (dSq hg))) (dMul 128 (dSq (M.H.sub_mem hH hg))))
    (fun a => blockGap hp (f a) (g a) M.block h0 h1)
  simp only [avAdd, avSub, avMul] at hAveraged
  -- Express the squared norm of H as the original moment to match the noise loss.
  have hNoiseLoss := noiseCost hH h0 h1
  have hMoment : dot M.law H H = M.law.avg (fun a => moment p (f a)) := by
    simp only [dot, H, ← sq, signedPower_sq, moment]
  rw [hMoment] at hNoiseLoss
  unfold levelPair at hNoiseLoss ⊢
  unfold dot at hg2 ⊢
  simp only [sq] at hAveraged
  -- Subtract the allowed cost of g from 61/64 of the moment.
  linarith only [hAveraged, hNoiseLoss, hg2]
end
end HeatCube.Replicas
