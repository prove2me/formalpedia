-- Prove2me | Theorems.hex_dd.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_homog_one_zero_2a8c4cfcc64b
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_homog_one_zero_2a8c4cfcc64b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:02.389674+00:00
-- url     : https://prove2.me/theorems/ddf43879-19e7-5ca7-9d1b-e75496114c9e
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading homog one zero 2a8c4cfcc64b: P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading homog one zero 2a8c4cfcc64b
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading homog one zero 2a8c4cfcc64b construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg JPoly Leading homog one zero 2a8c4cfcc64b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PJPolyLeading.lean#L20-L32

import Mathlib
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_62.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_homog_one_zero_2a8c4cfcc64b (Q : ℤ[X]) :
    JPolyLeading.homog Q (1, 0) = (Q.leadingCoeff : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«JPolyLeading».«homog_one_zero» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_homog_one_zero_2a8c4cfcc64b
