-- Prove2me | Theorems.hex_dc.hex_84.Thm_UpperTheory_ConvolutionTheory_G_quotLin_of
-- name    : UpperTheory.ConvolutionTheory.G.quotLin_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:27:26.283131+00:00
-- url     : https://prove2.me/theorems/dc840ec7-d6f8-50af-bf57-d437816d3343
-- title:
--   G: quot Lin of
-- statement:
--   The G construction uses the quot Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotLin.lean#L71-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotLin.lean#L71-L97

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_f8.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open UpperTheory.ConvolutionTheory.G

theorem UpperTheory.ConvolutionTheory.G.quotLin_of :
    UpperTheory.ConvolutionTheory.G.NormEx → UpperTheory.ConvolutionTheory.G.QuotEq → UpperTheory.ConvolutionTheory.G.QuotLin := by sorry
