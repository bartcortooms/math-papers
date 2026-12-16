import UTensor
import UBase
import UDense
import ULower
import HierarchyMain

/-! Fixed-error and uniform lower bounds, assembled without assumptions. -/
namespace Hierarchy

theorem uniform_examples : UniformLower :=
  uniform_lower linear lift_witness (dense tilt_base tensor) compose conclude

theorem diagonal : FixedError := fixed_error uniform_examples

#print axioms Hierarchy.uniform_examples
#print axioms Hierarchy.diagonal

end Hierarchy

