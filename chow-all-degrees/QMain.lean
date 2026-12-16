import QBudget
import QChoose
import QClouds
import QDetect
import QDual
import QDuality
import QFeatures
import QFinish
import QHead
import QIsolate
import QNormalize
import QPack
import QRectangular
import QSelect
import QShort
import QSlope
import QSplit
import QTruncate
import QVector

/-! No hypotheses beyond the standalone statement in ExpectedQuadratic. -/
namespace Chow.Q

theorem robust : ExpectedQuadratic.Robust := by
  have hs : Short := short clouds dual pack
  have hf : Features := features (isolate hs) (slope hs) budget
  have hh : Head := head two_copies (rectangular vector_bound)
  exact finish normalize hh split_score (choose select_span) (detect hf truncate) duality

#print axioms Chow.Q.robust
end Chow.Q
