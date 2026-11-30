-- Prove2me | Theorems.hex_e5.hex_ed.Thm_GlobalTheory_OrbitPlan_logTerm_nonneg
-- name    : GlobalTheory.OrbitPlan.logTerm_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:23:24.587596+00:00
-- url     : https://prove2.me/theorems/e5ed2810-700c-431f-8514-61ea0bd06925
-- title:
--   Orbit Plan: log Term nonneg
-- statement:
--   The Orbit Plan construction uses the log Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrbitSumFiftyOne.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrbitSumFiftyOne.lean#L28-L33

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_ab.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBoundStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrbitSumFiftyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OrbitPlan

theorem GlobalTheory.OrbitPlan.logTerm_nonneg {l n : ℕ} (hl : 5 ≤ l) (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) * (Real.logb l n + 1) := by sorry
