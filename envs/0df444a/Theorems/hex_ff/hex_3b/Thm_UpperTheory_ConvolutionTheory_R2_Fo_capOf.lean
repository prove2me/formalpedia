-- Prove2me | Theorems.hex_ff.hex_3b.Thm_UpperTheory_ConvolutionTheory_R2_Fo_capOf
-- name    : UpperTheory.ConvolutionTheory.R2.Fo.capOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T03:14:02.838485+00:00
-- url     : https://prove2.me/theorems/ff3ba255-5d4b-538a-978a-4f751d97eecc
-- title:
--   Fo: cap Of
-- statement:
--   The Fo construction uses the cap Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/CapOf.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/CapOf.lean#L10-L23

import Definitions.hex_ac.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_OpsEx
import Definitions.hex_27.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_LamEx
import Definitions.hex_62.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CapLam
import Definitions.hex_58.hex_60.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_CapOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.Fo.capOf : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), (∀ O, LieLift O W M π) → (∀ O, MoveE O W M π) → St.Cap W M π := by sorry
