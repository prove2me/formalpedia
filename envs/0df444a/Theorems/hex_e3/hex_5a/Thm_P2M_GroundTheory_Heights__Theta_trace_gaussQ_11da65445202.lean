-- Prove2me | Theorems.hex_e3.hex_5a.Thm_P2M_GroundTheory_Heights__Theta_trace_gaussQ_11da65445202
-- name    : P2M_GroundTheory_Heights__Theta_trace_gaussQ_11da65445202
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:54:21.446401+00:00
-- url     : https://prove2.me/theorems/e35acec8-190c-413c-9f11-23d7def2d415
-- title:
--   P2 M Ground Theory Heights  Theta trace gauss Q 11da65445202: P2 M Ground Theory Heights  Theta trace gauss Q 11da65445202
-- statement:
--   The P2 M Ground Theory Heights  Theta trace gauss Q 11da65445202 construction uses the P2 M Ground Theory Heights  Theta trace gauss Q 11da65445202 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/GaussianExample.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/GaussianExample.lean#L32-L38

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Automorphic Matrix

theorem P2M_GroundTheory_Heights__Theta_trace_gaussQ_11da65445202 (z : GaussQ) : Algebra.trace ℚ GaussQ z = 2 * z.re := by sorry

alias «GroundTheory».«Heights₂».«Theta».«trace_gaussQ» := P2M_GroundTheory_Heights__Theta_trace_gaussQ_11da65445202
