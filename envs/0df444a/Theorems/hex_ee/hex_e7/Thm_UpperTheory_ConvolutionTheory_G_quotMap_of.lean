-- Prove2me | Theorems.hex_ee.hex_e7.Thm_UpperTheory_ConvolutionTheory_G_quotMap_of
-- name    : UpperTheory.ConvolutionTheory.G.quotMap_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:33.322227+00:00
-- url     : https://prove2.me/theorems/eee747ea-a1e7-5ba4-972e-b03d44fc97de
-- title:
--   G: quot Map of
-- statement:
--   The G construction uses the quot Map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotMap.lean#L6-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotMap.lean#L6-L61

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_63.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal

theorem UpperTheory.ConvolutionTheory.G.quotMap_of :
    UpperTheory.ConvolutionTheory.G.NormEx → UpperTheory.ConvolutionTheory.G.QuotEq → UpperTheory.ConvolutionTheory.G.QuotMap := by sorry
