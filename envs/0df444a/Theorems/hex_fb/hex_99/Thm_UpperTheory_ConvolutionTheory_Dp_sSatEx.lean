-- Prove2me | Theorems.hex_fb.hex_99.Thm_UpperTheory_ConvolutionTheory_Dp_sSatEx
-- name    : UpperTheory.ConvolutionTheory.Dp.sSatEx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:24:04.807737+00:00
-- url     : https://prove2.me/theorems/fb996a2a-3a44-5795-a056-e1eeabbde836
-- title:
--   Dp: s Sat Ex
-- statement:
--   The Dp construction uses the s Sat Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatEx.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatEx.lean#L18-L47

import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_7f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
import Definitions.hex_ad.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FixedDense
import Definitions.hex_0a.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SatIff
import Definitions.hex_16.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
import Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_e2.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatEx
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

theorem UpperTheory.ConvolutionTheory.Dp.sSatEx :
    UpperTheory.ConvolutionTheory.Dp.SSatEx := by sorry
