-- Prove2me | Theorems.hex_fe.hex_9c.Thm_UpperTheory_ConvolutionTheory_R2_Ff_wtInt
-- name    : UpperTheory.ConvolutionTheory.R2.Ff.wtInt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:45:46.492516+00:00
-- url     : https://prove2.me/theorems/fe9c948b-b9ac-59fd-b6bd-f9a8af7d8100
-- title:
--   Ff: wt Int
-- statement:
--   The Ff construction uses the wt Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/WtEqComp.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/WtEqComp.lean#L20-L35

import Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_UnfoldedThetaIntegralConvergesSimilitudeOne
import Definitions.hex_36.hex_08.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_WtEqComp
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
set_option synthInstance.maxSize 1000

theorem UpperTheory.ConvolutionTheory.R2.Ff.wtInt :
    ∀ (F : Type) [Field F] [NumberField F], WtInt F := by sorry
