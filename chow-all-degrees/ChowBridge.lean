import ChowInterfaces
import Mathlib.Tactic.Ring

namespace Chow
noncomputable section
open Finset
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem lin_liftW (B : Matrix ι (Fin d) ℤ) (v : Row d) (x : Cube ι) :
    lin (liftW B v) x = eval (view B x) v := by
  simp only [lin, liftW, eval, view, bit, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

end
end Chow
