-- Prove2me | Theorems.hex_e1.hex_11.Thm_GlobalTheory_ArcDatumExists_isUnit_det_letM
-- name    : GlobalTheory.ArcDatumExists.isUnit_det_letM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:47:32.591663+00:00
-- url     : https://prove2.me/theorems/e111f9f0-368e-55df-ada8-2772a3d1f3a8
-- title:
--   Arc Datum Exists: is Unit det let M
-- statement:
--   The Arc Datum Exists construction uses the is Unit det let M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecEqOfSecBCIdOne.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecEqOfSecBCIdOne.lean#L18-L29

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_eb.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcPtX
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfEqMulInvPow
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsArcFr
import Definitions.hex_0c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecEqOfSecBCIdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open MonoidalCategory CartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcDatumExists

theorem GlobalTheory.ArcDatumExists.isUnit_det_letM {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
    (K : Type) [Field K] (τ : E →+* ℂ) : IsUnit (letM Dw K τ).det := by sorry
