-- Prove2me | Theorems.hex_f5.hex_b2.Thm_UpperTheory_ConvolutionTheory_L1_matchProd
-- name    : UpperTheory.ConvolutionTheory.L1.matchProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:58:48.335175+00:00
-- url     : https://prove2.me/theorems/f5b2f0a1-2338-53ed-a86a-d3a0e72db10d
-- title:
--   L1: match Prod
-- statement:
--   The L1 construction uses the match Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/MatchProd.lean#L31-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/MatchProd.lean#L31-L96

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
import Definitions.hex_c1.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchFin
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_40.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_GlueBasic
import Definitions.hex_4a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Geo

theorem UpperTheory.ConvolutionTheory.L1.matchProd :
    UpperTheory.ConvolutionTheory.L1.MatchProd := by sorry
