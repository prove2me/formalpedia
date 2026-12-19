-- Prove2me | Theorems.hex_eb.hex_86.Thm_UpperTheory_ConvolutionTheory_L1_bumpEx
-- name    : UpperTheory.ConvolutionTheory.L1.bumpEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:43:17.309727+00:00
-- url     : https://prove2.me/theorems/eb86b55e-ec17-5713-82a5-361331e388c9
-- title:
--   L1: bump Ex
-- statement:
--   The L1 construction uses the bump Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/BumpEx.lean#L243-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/BumpEx.lean#L243-L340

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_BumpEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1

theorem UpperTheory.ConvolutionTheory.L1.bumpEx :
    UpperTheory.ConvolutionTheory.L1.BumpEx := by sorry
