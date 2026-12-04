-- Prove2me | Theorems.hex_e5.hex_2d.Thm_OAI_PiExponent_InterpolationDatum_curve_separated_weight_products
-- name    : OAI.PiExponent.InterpolationDatum.curve_separated_weight_products
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:57:11.539331+00:00
-- url     : https://prove2.me/theorems/e52d67aa-f2db-5fc6-aa5b-743019d10cb9
-- title:
--   Strict separation of degree and jet weight products
-- statement:
--   For admissible interpolation data, the ordering of the index sets at their last difference gives a strict comparison between the products of their degree weights and jet weights.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/AdmissibleCurveWeights.lean#L129-L166

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

open OAI OAI.PiExponent

namespace OAI.PiExponent.InterpolationDatum
noncomputable section
open scoped BigOperators
variable (d : InterpolationDatum)

lemma curve_separated_weight_products (A B : Finset (Fin (d.m + 1)))
    (hcard : A.card = B.card) (i : Fin (d.m + 1)) (hi : i ≠ 0)
    (hiA : i ∈ A) (hiB : i ∉ B)
    (hhigh : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    PersistentWeightComparison.comparisonConstant d.m d.sigma *
      (∏ j ∈ B, (d.curveJetWeights j : ℝ)) <
      ∏ j ∈ A, (d.curveDegreeWeights j : ℝ) := by sorry

end
end OAI.PiExponent.InterpolationDatum
