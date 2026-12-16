import ExpectedChow
import ChowAnti
import ChowReduction
import ChowFrame
import ChowFourier
import ChowCounting
import ChowClip
import ChowDet
import ChowCramer
import ChowTail
import ChowTypical
import ChowCompression
import ChowSlab
import ChowScale
import ChowAffine

/-! Composition and comparison with an independent, expanded specification. -/
namespace Chow
noncomputable section

theorem compression : Compression :=
  compress_core anti reduction (frame counting grid) (typical tail) clip counting determinants cramer

theorem robust_chow : RobustChow :=
  affine_chow (homogeneous_chow (slab_chow compression))

theorem main : ExpectedChow.Statement := by
  intro ι _ _ a t g L hL hg
  have hb (b : Bool) : bit b = ExpectedChow.signBit b := by
    cases b <;> simp [bit, zi, ExpectedChow.signBit]
  simpa only [sgn, lin, hb, sub_neg, err, energy, corr, avg, ExpectedChow.mean]
    using robust_chow ι a t g L hL hg

#print axioms Chow.compression
#print axioms Chow.robust_chow
#print axioms Chow.main

end
end Chow
