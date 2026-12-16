import UBoolRound
import UCoins
import UHard
import QMain
import DMain

/-! Complete finite guarantees. The statements are defined in the
Expected*.lean files, independently of the proof files. -/
namespace Hierarchy

theorem boolean_lower : BooleanLower := by
  have finish := boolean_conclude coins
  have supply := Uniform.supply_all linear lift_witness compose
  refine ⟨fun r L h => finish _ _ _ (Uniform.original linear (supply r) h),
    fun r j _ => finish _ _ _ (supply r j), ?_⟩
  intro r j hr
  cases r with
  | zero => omega
  | succ r =>
    exact finish _ _ _ (Uniform.from_seed linear compose r 1 (supply r)
      (dense_from tilt_base tensor 65538 (r+2) hr) j)

#print axioms Hierarchy.boolean_lower
#print axioms Hierarchy.no_quasipolynomial
#print axioms Hierarchy.all_degrees
#print axioms Hierarchy.uniform_examples
#print axioms Hierarchy.diagonal
#print axioms Chow.Q.robust
#print axioms Chow.Deg.upper
#print axioms Chow.Deg.uniform_upper

end Hierarchy

