-- Prove2me | Theorems.hex_f6.hex_9f.Thm_P2M_UpperTheory_ConvolutionTheory_R2_M_gl_cD__eb502aeaf2f2
-- name    : P2M_UpperTheory_ConvolutionTheory_R2_M_gl_cD__eb502aeaf2f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:05:49.644756+00:00
-- url     : https://prove2.me/theorems/f69fd080-3133-5126-875c-efe700797ad3
-- title:
--   P2 M Upper Theory Convolution Theory R2 M gl c D  eb502aeaf2f2: P2 M Upper Theory Convolution Theory R2 M gl c D  eb502aeaf2f2
-- statement:
--   The P2 M Upper Theory Convolution Theory R2 M gl c D  eb502aeaf2f2 construction uses the P2 M Upper Theory Convolution Theory R2 M gl c D  eb502aeaf2f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/ContinuousEntry.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ReductionDomains/ContinuousEntry.lean#L59-L60

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_6e.hex_03.Def_GroundTheory_HeightsAndTheta_Theta_FundDomain
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open scoped Classical ENNReal NNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
open UpperTheory.ConvolutionTheory.R2.M

theorem P2M_UpperTheory_ConvolutionTheory_R2_M_gl_cD__eb502aeaf2f2 (t : (A F)ˣ) (g : G1 F) : gl (cD t g) = dM t * gl g * (dM t)⁻¹ := by sorry

alias «UpperTheory».«ConvolutionTheory».«R2».«M».«gl_cD'» := P2M_UpperTheory_ConvolutionTheory_R2_M_gl_cD__eb502aeaf2f2
