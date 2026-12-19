-- Prove2me | Theorems.hex_f6.hex_65.Thm_UpperTheory_ConvolutionTheory_Dp_satIff
-- name    : UpperTheory.ConvolutionTheory.Dp.satIff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:07:43.445467+00:00
-- url     : https://prove2.me/theorems/f665f378-fa96-559b-bfcc-1ebbbe3075f4
-- title:
--   Dp: sat Iff
-- statement:
--   The Dp construction uses the sat Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SatIff.lean#L25-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SatIff.lean#L25-L78

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_7f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
import Definitions.hex_ad.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FixedDense
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_0a.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V

theorem UpperTheory.ConvolutionTheory.Dp.satIff :
    UpperTheory.ConvolutionTheory.Dp.SatIff := by sorry
