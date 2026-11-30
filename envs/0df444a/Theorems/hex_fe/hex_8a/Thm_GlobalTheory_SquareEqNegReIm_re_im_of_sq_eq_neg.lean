-- Prove2me | Theorems.hex_fe.hex_8a.Thm_GlobalTheory_SquareEqNegReIm_re_im_of_sq_eq_neg
-- name    : GlobalTheory.SquareEqNegReIm.re_im_of_sq_eq_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:12:03.441196+00:00
-- url     : https://prove2.me/theorems/fe8af459-2065-5f21-92d2-f648ddc615ea
-- title:
--   Square Eq Neg Re Im: re im of sq eq neg
-- statement:
--   The Square Eq Neg Re Im construction uses the re im of sq eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ReEqZeroAndImSq.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ReEqZeroAndImSq.lean#L8-L16

import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SquareEqNegReIm

theorem GlobalTheory.SquareEqNegReIm.re_im_of_sq_eq_neg {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (hz : z ^ 2 = -(c : ℂ)) :
    z.re = 0 ∧ z.im ^ 2 = c := by sorry
