-- Prove2me | Theorems.hex_f6.hex_e5.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_mul_ratMat_mul
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.mul_ratMat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:20.660086+00:00
-- url     : https://prove2.me/theorems/f6e5aa8a-f71e-5a06-8b34-3a4a7e6cf9e1
-- title:
--   Unfold GL: mul rat Mat mul
-- statement:
--   The Unfold GL construction uses the mul rat Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L76-L83

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.mul_ratMat_mul (y : AdelicGLn.AdelicGL K n) (Z : Matrix (Fin n) (Fin n) K) (γ : GL (Fin n) K)
    (g : normOneGL K n) :
    (y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (Z * (γ : Matrix (Fin n) (Fin n) K)) *
        ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      (y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat Z *
        (((ratOne K n γ * g : normOneGL K n) : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
