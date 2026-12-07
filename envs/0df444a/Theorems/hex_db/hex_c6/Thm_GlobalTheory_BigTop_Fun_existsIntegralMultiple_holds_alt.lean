-- Prove2me | Theorems.hex_db.hex_c6.Thm_GlobalTheory_BigTop_Fun_existsIntegralMultiple_holds_alt
-- name    : GlobalTheory.BigTop.Fun.existsIntegralMultiple_holds_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:50:36.832265+00:00
-- url     : https://prove2.me/theorems/dbc683f7-dee1-5f81-9261-40caae580f0d
-- title:
--   Fun: exists Integral Multiple holds alt
-- statement:
--   The Fun construction uses the exists Integral Multiple holds alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ExistsIntegralMultipleHolds.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ExistsIntegralMultipleHolds.lean#L12-L26

import Definitions.hex_a3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingFunctionBound
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_d1.hex_59.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsIntegralMultipleHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Filter Asymptotics
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun

theorem GlobalTheory.BigTop.Fun.existsIntegralMultiple_holds_alt : _root_.GlobalTheory.BigTop.Fun.ScaleCondition := by sorry
