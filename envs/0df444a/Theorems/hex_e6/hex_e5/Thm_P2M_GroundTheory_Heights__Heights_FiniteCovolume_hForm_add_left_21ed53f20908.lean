-- Prove2me | Theorems.hex_e6.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_hForm_add_left_21ed53f20908
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_hForm_add_left_21ed53f20908
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:21:36.859585+00:00
-- url     : https://prove2.me/theorems/e6e55fdc-f9d7-4dd6-b820-c7bb652a88f8
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume h Form add left 21ed53f20908: P2 M Ground Theory Heights  Heights Finite Covolume h Form add left 21ed53f20908
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume h Form add left 21ed53f20908 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume h Form add left 21ed53f20908 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PUnipotentModulusMatrix.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PUnipotentModulusMatrix.lean#L17-L18

import Mathlib
import Definitions.hex_4e.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentModulusMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (H : Matrix ι ι ℂ)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_hForm_add_left_21ed53f20908 (u u' z : ι → ℂ) : hForm H (u + u') z = hForm H u z + hForm H u' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«hForm_add_left» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_hForm_add_left_21ed53f20908
