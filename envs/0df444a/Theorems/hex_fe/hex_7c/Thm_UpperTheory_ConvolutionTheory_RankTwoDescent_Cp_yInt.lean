-- Prove2me | Theorems.hex_fe.hex_7c.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Cp_yInt
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.yInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:08:05.735036+00:00
-- url     : https://prove2.me/theorems/fe7c7eed-c50e-5175-91e0-7e00a6f9ed74
-- title:
--   Cp: y Int
-- statement:
--   The Cp construction uses the y Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/ContInfPart.lean#L210-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/ContInfPart.lean#L210-L216

import Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
import Definitions.hex_98.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_LatSum
import Definitions.hex_78.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UnitsCpt
import Definitions.hex_ea.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SzLaws
import Definitions.hex_9c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ContinuousPrN
import Definitions.hex_2e.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_AbLower
import Definitions.hex_1e.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_HermitianMatrixBasisOne
import Definitions.hex_31.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ZDom
import Definitions.hex_67.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ActCont
import Definitions.hex_c6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_ContInfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
open scoped Classical ENNReal

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.yInt :
    UpperTheory.ConvolutionTheory.RankTwoDescent.Cp.YInt := by sorry
