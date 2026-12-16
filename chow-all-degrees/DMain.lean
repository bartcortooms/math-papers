import DAffine
import DCopies
import DCost
import DCover
import DDetect
import DDifference
import DDiffuse
import DDigits
import DDrop
import DFinal
import DGraph
import DInit
import DIter
import DLeading
import DLog
import DMixed
import UOuter
import ExpectedUniform
import DPromote
import DRect
import DRows
import DSaturate
import DTail
import DTune
import DVector
import QClouds
import QDual
import QPack
import QShort
import QSlope
import QTruncate

/-! The upper theorem without additional hypotheses.
See ExpectedDegrees.lean and ExpectedHierarchy.lean for the statement. -/
namespace Chow.Deg

theorem uniform_upper : Hierarchy.UniformUpper := by
  have ht : TailBound :=
    tail_lemma (copies difference) (rect cover vector_bound) saturate
  have hp := promote ht leading fiber_poly drop_top
  have hs : Q.Short := Q.short Q.clouds Q.dual Q.pack
  have hd := digitize (Q.slope hs) leading (linear_part fiber_poly) digital_cost
  have term := terminal hd (digital_test Q.truncate)
  have he := end_cost rows tune term log_bound
  have hi (d t : ℕ) (ht : 1 ≤ t) (hd : t ≤ d) :=
    inner_cost rows tune hp iterate_bound (he d (ht.trans hd)) t ht hd
  have step := outer_step hyperplane (Chow.Deg.initialize ht)
    affine_start mixed_start full_rows tune hp he hi
  intro r L hr ι _ _ p g hpol hg _ hm
  exact FinalProof.finish L _ (uniform_outer_five step r L hr) g hpol hg hm

theorem upper : Hierarchy.UpperDegrees := by
  intro r hr
  refine ⟨Hierarchy.start r + 5, 0, fun L _ => ?_⟩
  rw [show L + (Hierarchy.start r + 5) = Hierarchy.start r + L + 5 by omega]
  exact uniform_upper r L hr

#print axioms Chow.Deg.uniform_upper

#print axioms Chow.Deg.upper
end Chow.Deg
