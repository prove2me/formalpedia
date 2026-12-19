-- Prove2me | Theorems.hex_de.hex_7b.Thm_UpperTheory_ConvolutionTheory_C_summandsSpan
-- name    : UpperTheory.ConvolutionTheory.C.summandsSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:35:00.489356+00:00
-- url     : https://prove2.me/theorems/de7b0f24-61f3-5949-9269-01758760cbff
-- title:
--   C: summands Span
-- statement:
--   The C construction uses the summands Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SummandsSpan.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SummandsSpan.lean#L79-L85

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.ConvolutionTheory.C.summandsSpan :
    UpperTheory.ConvolutionTheory.C.SummandsSpan := by sorry
