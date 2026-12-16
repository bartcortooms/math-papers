import Circuit
/-! The numerical separation theorem, including the affine negative test. -/
namespace SharpSpan.Separation
open Finset
noncomputable section
open scoped Classical

variable {α V Ω : Type} [DecidableEq α] [Fintype α] [Fintype Ω] [Fintype V]
variable {w k n t A L : ℕ}

theorem fair_hits (hL : 256 ≤ L) (hw : 32*w ≤ L) (B : α → V → Bool)
    (indB : LocalProduct (uniformWeight V) B (1/2) (2*L)) :
    Hits (uniformWeight V) (marked B) w (2^22*(L:ℝ)) (1/2^L) := by
  intro F width law
  let b := (L+1)/2
  have large : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have cut : (1/4:ℝ)^b ≤ 1/2^L := by
    rw [div_pow,one_pow,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold b; omega))
  have bc : 2*(b+w) ≤ 2*L := by unfold b; omega
  have wd : w < 2^L := lt_of_le_of_lt (by omega : w ≤ L) (Nat.lt_two_pow_self)
  have he : reserve L ≤ 1/2^L := by simp [reserve]
  have budget : 4096 * ((L+L:ℕ):ℝ) ≤ (1/2) * (2^22*(L:ℝ)) := by
    rw [Nat.cast_add]; linarith
  have key := hitting_dyadic law (by positivity) (uniformWeight V) B weightPos
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by positivity : 0 < (1:ℝ)/2^L)
    (by unfold b; omega : w ≤ b) cut wd (by omega) he budget width
    (fun s hs => indB s (hs.trans bc))
  have equiv (v : V) : hit F B v ↔ ∃ T ∈ F, T ⊆ marked B v := by
    simp only [hit, Finset.subset_iff, mem_marked]
  simpa only [mass, sum_filter, equiv, ite_not] using key.le

private theorem controls (hL : 256 ≤ L) (ht : 64*t ≤ L) (ha : 256*A ≤ L)
    (hat : A ≤ t) (hn : n ≤ 2^A) :
    (n:ℝ)*(1/16:ℝ)^(t+1) ≤ 1/16 ∧
    (n:ℝ) * (1/2^(A+4) + (↑(2^(16*(t+(A+4)+1)) : ℕ) : ℝ) * (1/2^L)) ≤ 1/8 ∧
    (1:ℝ)/2^L ≤ 1/8 := by
  let m := 16*(t+(A+4)+1)
  have cap : m + (A+4) ≤ L := by unfold m; omega
  have cost : (n:ℝ) * (1/2^(A+4)) ≤ 1/16 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),pow_add,one_mul]
    norm_num
    exact_mod_cast hn
  have first : (1/16:ℝ)^(t+1) ≤ 1/2^(A+4) := by
    rw [div_pow,one_pow,show (16:ℝ) = 2^4 by norm_num,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have second : (↑(2^m : ℕ) : ℝ) * (1/2^L) ≤ 1/2^(A+4) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) cap
  refine ⟨le_trans (mul_le_mul_of_nonneg_left first (by positivity)) cost,?_,?_⟩
  · rw [mul_add]
    exact (add_le_add cost ((mul_le_mul_of_nonneg_left second
      (Nat.cast_nonneg n)).trans cost)).trans (by norm_num)
  · rw [show (8:ℝ) = 2^3 by norm_num]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Theorem 6 with integer budget inequalities in place of divisibility
conditions. The statement even allows a real output thresholded at one. -/
theorem affine_separation [AddCommGroup V] [Module (ZMod 2) V]
    (hL : 256 ≤ L) (hk : 2 ≤ k) (ht : 1 ≤ t) (htL : 64*t ≤ L)
    (hw : 32*(k*t) ≤ L) (ha : 256*A ≤ L) (hat : A ≤ t) (hn : n ≤ 2^A)
    {p : Ω → ℝ} {X : Ω → Finset α} (hp : ∀ x, 0 ≤ p x) (one : mass p univ = 1)
    (spread : SpreadThrough p X (2^26*(L:ℝ)) (k*t))
    (B : α → V → Bool) (a : α → V →ₗ[ZMod 2] ZMod 2) (c : α → ZMod 2)
    (affine : ∀ i v, B i v = decide (a i v + c i = 1))
    (indB : LocalProduct (uniformWeight V) B (1/2) (2*L))
    {f : Signal α} (circuit : Computes k n f) (accept : ∀ x, 0 < p x → 1 ≤ f (X x)) :
    1/2 < mass (uniformWeight V) (univ.filter fun v => 1 ≤ f (marked B v)) := by
  have large : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨pos,neg,small⟩ := controls hL htL ha hat hn
  have tw : t ≤ k*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ k by omega)
  rw [show (2:ℝ)^26*L = 16*(2^22*(L:ℝ)) by ring] at spread
  exact separate hp weightPos one weightTotal (by positivity) spread
    (fair_hits hL hw B indB) (capture_affine B a c affine t (A+4))
    (by positivity) ht le_rfl tw pos neg small circuit accept

#print axioms affine_separation

end
end SharpSpan.Separation
