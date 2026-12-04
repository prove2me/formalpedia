-- Prove2me | Theorems.hex_dd.hex_e9.Thm_UpperTheory_ConvolutionTheory_Tf_unimod
-- name    : UpperTheory.ConvolutionTheory.Tf.unimod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:15.298606+00:00
-- url     : https://prove2.me/theorems/dde9502d-e223-5428-89d1-17199678199d
-- title:
--   Tf: unimod
-- statement:
--   The Tf construction uses the unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/Unimod.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/Unimod.lean#L17-L23

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_29.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_Unimod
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
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise

theorem UpperTheory.ConvolutionTheory.Tf.unimod :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (∀ (ν : Measure (archGroup K n)) [ν.IsHaarMeasure], ν.IsMulRightInvariant ∧ ν.IsInvInvariant) ∧
      ∀ (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], m.IsMulRightInvariant ∧ m.IsInvInvariant := by sorry
