-- Prove2me | Theorems.hex_e5.hex_2c.Thm_UpperTheory_ConvolutionTheory_R2_Fo_lamEx
-- name    : UpperTheory.ConvolutionTheory.R2.Fo.lamEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:01:28.330657+00:00
-- url     : https://prove2.me/theorems/e52ca5a7-f4d8-5166-8be7-2697c8436e2f
-- title:
--   Fo: lam Ex
-- statement:
--   The Fo construction uses the lam Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/LamEx.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/LamEx.lean#L10-L40

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_aa.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_LiftLin
import Definitions.hex_19.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_Smooth
import Definitions.hex_27.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_LamEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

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

theorem UpperTheory.ConvolutionTheory.R2.Fo.lamEx :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (π : TR.CuspSub F 2), ∃ Λ : TR.Sm F 2 →ₗ[ℂ] S4 F →ₗ[ℂ] Sm E 2, ∀ f ∈ π.V, ∀ φ ∈ Fock D.δ, (Λ f φ).1 = lift W M f.1 φ := by sorry
