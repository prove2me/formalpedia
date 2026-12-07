-- Prove2me | Theorems.hex_f3.hex_db.Thm_UpperTheory_ConvolutionTheory_R2_C_idxRat
-- name    : UpperTheory.ConvolutionTheory.R2.C.idxRat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:12.582953+00:00
-- url     : https://prove2.me/theorems/f3db7d73-771d-53c5-b93f-b07ce02dd6ac
-- title:
--   C: idx Rat
-- statement:
--   The C construction uses the idx Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/IdxRat.lean#L49-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/IdxRat.lean#L49-L91

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_1c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ChirpFunctionalSymm
import Definitions.hex_73.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_QuadraticFormShiftExpand
import Definitions.hex_ff.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_QuaternaryFormUnitScaling
import Definitions.hex_96.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_FtBasic
import Definitions.hex_68.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_TestEx
import Definitions.hex_5f.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ChirpQ
import Definitions.hex_79.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_IdxRat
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
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.C.idxRat :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (δ : F), δ ≠ 0 → ∀ t : F, t ≠ 0 → IsIdx δ (rt t) 1 := by sorry
