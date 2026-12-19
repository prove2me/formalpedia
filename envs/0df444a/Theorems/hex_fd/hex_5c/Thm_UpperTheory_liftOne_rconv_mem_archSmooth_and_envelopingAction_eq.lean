-- Prove2me | Theorems.hex_fd.hex_5c.Thm_UpperTheory_liftOne_rconv_mem_archSmooth_and_envelopingAction_eq
-- name    : UpperTheory.liftOne_rconv_mem_archSmooth_and_envelopingAction_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:51:35.815772+00:00
-- url     : https://prove2.me/theorems/fd5cfec5-b847-5ab5-bf8b-58e0b3f2673d
-- title:
--   Upper Theory: lift One rconv mem arch Smooth and enveloping Action eq
-- statement:
--   The Upper Theory construction uses the lift One rconv mem arch Smooth and enveloping Action eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LiftOneRconvMemArchSmoothAndEnvelopingActionEq.lean#L56-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LiftOneRconvMemArchSmoothAndEnvelopingActionEq.lean#L56-L89

import Definitions.hex_8c.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_08.hex_98.Def_Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvMemArchSmoothAndEnvelopingActionEq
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
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C

theorem UpperTheory.liftOne_rconv_mem_archSmooth_and_envelopingAction_eq :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], Compat μ ν m →
          ∀ (β : TI K n) (e : TF K n), SmoothT β → ∀ φ : LL μ,
          ∃ h : liftOne (rconv (rationalGLOne K n) μ (tens β e) φ) ∈ archSmooth K n, ∀ u : UC K n,
            (uAct u ⟨_, h⟩ : AdelicGLn.AdelicGL K n → ℂ) = liftOne (rconv (rationalGLOne K n) μ (tens (lact u β) e) φ) := by sorry
