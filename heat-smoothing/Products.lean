import CoordinateLift
import ProductHilbert

/-!
# Product bounds in terms of coordinate averages

These are the public conclusions for the extension in `products.md`, §3, mentioned
in §8 of `heat.tex`. The hypotheses use coordinate averages and independent slots
as described in `Product.md`. The lift constructed in `CoordinateLift` turns these
data into the spectral model needed for the product versions of Theorem 1 and (3).
-/

namespace HeatCube.Replicas
open Coordinates
noncomputable section

/-- Product versions of §1, (3) and Theorem 1, (1)–(2) of `heat.tex`, for scalar
observations. Rewrite the coordinate generator and resampling flow as spectral sums,
then pass the coordinate tail condition to each low-order projection. -/
theorem coordinateBound : CoordinateBound := by
  intro Ω n m d p t C f hd hp ht hf hft F c
  have hHalf : F ∈ C.H := C.half f hf
  rw [genEq hHalf, genEq (C.incl hf), flowEq]
  exact productBound Ω n m d p t C.lift f hd hp ht hf (fun S => tailBand hft S)

/-- Product analogue of the Hilbert-space norm bounds in Theorem 1, (2) of
`heat.tex`. As in §5 the hypotheses are tested by scalar projections. Equality of
the projected moments suffices for both norm estimates. -/
theorem coordinateHilbertBound : CoordinateHilbertBound := by
  intro Ω E _ _ n m d p t C F G V hd hp ht hF hG hV hf hg hv
  refine productHilbertBound Ω E n m d p t C.lift F G V hd hp ht hF hG hV ?_ ?_ ?_
  -- Each scalar projection of the input has vanishing low-order components.
  · intro w
    exact ⟨(hf w).1,fun S => tailBand (hf w).2 S⟩
  -- Transfer the two moment identities separately along the lift.
  · intro w
    have hMoment := hg w
    rw [genEq (C.incl (hf w).1)] at hMoment
    exact hMoment
  · intro w
    have hMoment := hv w
    rw [flowEq] at hMoment
    exact hMoment

#print axioms coordinateBound
#print axioms coordinateHilbertBound
end
end HeatCube.Replicas
