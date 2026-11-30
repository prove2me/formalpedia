-- Prove2me | Theorems.hex_e1.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_at_example_528ed503d78b
-- name    : P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_at_example_528ed503d78b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:10.736931+00:00
-- url     : https://prove2.me/theorems/e184a264-2b28-5430-a6e4-5533bc502a48
-- title:
--   P2 M Ground Theory Heights  Heights Flat Theorem Flat Norm Constant at example 528ed503d78b: P2 M Ground Theory Heights  Heights Flat Theorem Flat Norm Constant at example 528ed503d78b
-- statement:
--   The P2 M Ground Theory Heights  Heights Flat Theorem Flat Norm Constant at example 528ed503d78b construction uses the P2 M Ground Theory Heights  Heights Flat Theorem Flat Norm Constant at example 528ed503d78b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlatDegree/Statements.lean#L172-L175

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField

theorem P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_at_example_528ed503d78b (h : FlatNormConstant.Statement) :
    hodgeNormSq exPoint ![![1, 0]] ![exW] =
      Complex.normSq (frameMatrix ![![1, 0]] ![exW]).det * |exH.det.re| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlatTheorem».«FlatNormConstant».«at_example» := P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatNormConstant_at_example_528ed503d78b
