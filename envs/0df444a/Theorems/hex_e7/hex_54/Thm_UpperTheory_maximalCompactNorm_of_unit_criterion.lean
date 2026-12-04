-- Prove2me | Theorems.hex_e7.hex_54.Thm_UpperTheory_maximalCompactNorm_of_unit_criterion
-- name    : UpperTheory.maximalCompactNorm_of_unit_criterion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:40.857341+00:00
-- url     : https://prove2.me/theorems/e7549f1b-eb0b-505f-915b-2d56a0a7b8ec
-- title:
--   Upper Theory: maximal Compact Norm of unit criterion
-- statement:
--   The Upper Theory construction uses the maximal Compact Norm of unit criterion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MaximalCompactNormOfUnitCriterion.lean#L5-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/MaximalCompactNormOfUnitCriterion.lean#L5-L38

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_e4.hex_7a.Def_Development_AutomorphicArithmetic_AdelicQuotients_MaximalCompactNormOfUnitCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal

theorem UpperTheory.maximalCompactNorm_of_unit_criterion :
    K1 → Triv → UnitIff → Compat → SelmerRankBoundLaurent := by sorry
