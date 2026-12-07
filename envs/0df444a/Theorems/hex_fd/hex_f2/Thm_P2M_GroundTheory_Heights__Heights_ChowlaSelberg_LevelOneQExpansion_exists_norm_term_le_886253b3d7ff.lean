-- Prove2me | Theorems.hex_fd.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_norm_term_le_886253b3d7ff
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_norm_term_le_886253b3d7ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:38.306073+00:00
-- url     : https://prove2.me/theorems/fdf2d29c-7aac-5881-92fe-1c6c0ba3e3da
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists norm term le 886253b3d7ff: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists norm term le 88
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists norm term le 886253b3d7ff construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists norm term le 886253b3d7ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L19-L31

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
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
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_norm_term_le_886253b3d7ff {a : PowerSeries ℤ} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (h : Summable (term a z₀)) :
    ∃ M : ℝ, ∀ (z : ℂ) (n : ℕ), ‖term a z n‖ ≤ M * (‖z‖ / ‖z₀‖) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«exists_norm_term_le» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_norm_term_le_886253b3d7ff
