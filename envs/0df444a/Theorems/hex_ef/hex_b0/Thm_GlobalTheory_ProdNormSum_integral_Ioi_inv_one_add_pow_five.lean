-- Prove2me | Theorems.hex_ef.hex_b0.Thm_GlobalTheory_ProdNormSum_integral_Ioi_inv_one_add_pow_five
-- name    : GlobalTheory.ProdNormSum.integral_Ioi_inv_one_add_pow_five
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:42.847684+00:00
-- url     : https://prove2.me/theorems/efb04eec-8dee-5a17-a86e-822a243db0bb
-- title:
--   Prod Norm Sum: integral Ioi inv one add pow five
-- statement:
--   The Prod Norm Sum construction uses the integral Ioi inv one add pow five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L10-L42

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

theorem GlobalTheory.ProdNormSum.integral_Ioi_inv_one_add_pow_five :
    IntegrableOn (fun y : ℝ => ((1 + y) ^ 5)⁻¹) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), ((1 + y) ^ 5)⁻¹ = 1 / 4 := by sorry
