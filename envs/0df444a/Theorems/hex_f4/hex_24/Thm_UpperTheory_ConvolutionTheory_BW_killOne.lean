-- Prove2me | Theorems.hex_f4.hex_24.Thm_UpperTheory_ConvolutionTheory_BW_killOne
-- name    : UpperTheory.ConvolutionTheory.BW.killOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:30:24.037461+00:00
-- url     : https://prove2.me/theorems/f42400cb-aeb3-508f-87ae-4fd3e9b625bd
-- title:
--   BW: kill One
-- statement:
--   The BW construction uses the kill One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/KillOne.lean#L108-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/KillOne.lean#L108-L130

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CommuteCenterRtInfGL
import Definitions.hex_e0.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AbsKill
import Definitions.hex_d2.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ExistsFinMap
import Definitions.hex_1c.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoeffProdOneAdd
import Definitions.hex_69.hex_03.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open UpperTheory.ConvolutionTheory.BW GlobalTheory.CuspRep PositivityTheory.Rg.Fx

theorem UpperTheory.ConvolutionTheory.BW.killOne :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], UpperTheory.ConvolutionTheory.BW.KillOne E := by sorry
