-- Prove2me | Theorems.hex_fd.hex_c3.Thm_GlobalTheory_CompanionTheory_WTC_weilThetaConvergence_of_core
-- name    : GlobalTheory.CompanionTheory.WTC.weilThetaConvergence_of_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:49:34.999367+00:00
-- url     : https://prove2.me/theorems/fdc39ff2-d25d-5186-b8c2-3c0b0d2f4e7a
-- title:
--   WTC: weil Theta Convergence of core
-- statement:
--   The WTC construction uses the weil Theta Convergence of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/WeilThetaConvergence/WeilThetaConvergenceOfSiegelSet.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/WeilThetaConvergence/WeilThetaConvergenceOfSiegelSet.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaConvergenceOfSiegelSetStatement
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_23.hex_85.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilThetaConvergence_WeilThetaConvergenceOfSiegelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WTC

theorem GlobalTheory.CompanionTheory.WTC.weilThetaConvergence_of_core (h : PositivityTheory.ThKR.SiegelCore) : GlobalTheory.Published.WeilThetaConvergence := by sorry
