-- Prove2me | Theorems.hex_f6.hex_9a.Thm_OAI_PiExponent_AdmissibleCurveCoordinates_coordinates_generic_map
-- name    : OAI.PiExponent.AdmissibleCurveCoordinates.coordinates_generic_map
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:52:02.02416+00:00
-- url     : https://prove2.me/theorems/f69a3838-d2e0-52e9-96ca-2a07b6455a7d
-- title:
--   The generic map of an admissible curve in the interpolation chart
-- statement:
--   Evaluating the coordinate polynomials in the function field and applying the affine chart map gives the same morphism as the generic point followed by the given embedding.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveCoordinates.lean#L79-L107

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_ed.hex_33.Def_PiBaseB_Geometry_AdmissibleCurveCoordinates
import Definitions.hex_71.hex_5d.Def_PiBaseB_Geometry_AdmissibleCurveImage
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleCurveCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry
open CurveImageAffineCoordinates
variable (d : OAI.PiExponent.InterpolationDatum)
variable (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
variable (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x})

variable (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange)

theorem coordinates_generic_map :
    letI := _root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.sourceAlgebra d C
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (_root_.OAI.PiExponent.AdmissibleCurveCoordinates.General.coordinates d C hn hm)).toRingHom) ≫
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d = C.scheme.fromSpecStalk (genericPoint C.scheme) ≫
        C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d := by sorry

end PiExponent.AdmissibleCurveCoordinates

end

end OAI
