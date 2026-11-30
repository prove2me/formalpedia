-- Prove2me | Theorems.hex_ec.hex_15.Thm_GlobalTheory_ProdNormSum_finrank_complexSpace
-- name    : GlobalTheory.ProdNormSum.finrank_complexSpace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:35.569128+00:00
-- url     : https://prove2.me/theorems/ec15902b-715a-5c02-9c2f-e8bda37c1285
-- title:
--   Prod Norm Sum: finrank complex Space
-- statement:
--   The Prod Norm Sum construction uses the finrank complex Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum

theorem GlobalTheory.ProdNormSum.finrank_complexSpace (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by sorry
