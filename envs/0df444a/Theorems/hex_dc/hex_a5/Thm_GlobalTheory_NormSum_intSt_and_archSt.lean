-- Prove2me | Theorems.hex_dc.hex_a5.Thm_GlobalTheory_NormSum_intSt_and_archSt
-- name    : GlobalTheory.NormSum.intSt_and_archSt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:06:25.877032+00:00
-- url     : https://prove2.me/theorems/dca5048f-bc17-5116-8e16-64f40c40a476
-- title:
--   Norm Sum: int St and arch St
-- statement:
--   The Norm Sum construction uses the int St and arch St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralAndArchimedeanBounds.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralAndArchimedeanBounds.lean#L14-L15

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypothesesStatement
import Definitions.hex_f5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmThetaStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralAndArchimedeanBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum

theorem GlobalTheory.NormSum.intSt_and_archSt : IntSt ∧ ArchSt := by sorry
