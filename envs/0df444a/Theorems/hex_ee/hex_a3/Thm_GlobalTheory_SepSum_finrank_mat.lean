-- Prove2me | Theorems.hex_ee.hex_a3.Thm_GlobalTheory_SepSum_finrank_mat
-- name    : GlobalTheory.SepSum.finrank_mat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:20.966178+00:00
-- url     : https://prove2.me/theorems/eea32728-fd18-55b5-b918-c4fd152a6891
-- title:
--   Sep Sum: finrank mat
-- statement:
--   The Sep Sum construction uses the finrank mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L18-L21

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProductWeightsLeOfSeparatedGeometricMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SepPer Finset
open GlobalTheory GlobalTheory.SepSum
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

theorem GlobalTheory.SepSum.finrank_mat (n : ℕ) : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℂ) = 2 * n ^ 2 := by sorry
