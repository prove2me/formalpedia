-- Prove2me | Theorems.hex_fe.hex_42.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_map_toAddSubgroup__e3ac20c38860
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_map_toAddSubgroup__e3ac20c38860
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:37:27.956135+00:00
-- url     : https://prove2.me/theorems/fe42640a-d7b7-5303-a5d5-04f232e82cba
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements map to Add Subgroup  e3ac20c38860: P2 M Ground Theory Heights  Heights Nine Statements map to Add Subgroup  e3ac20c38860
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements map to Add Subgroup  e3ac20c38860 construction uses the P2 M Ground Theory Heights  Heights Nine Statements map to Add Subgroup  e3ac20c38860 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatStep.lean#L33-L36

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_map_toAddSubgroup__e3ac20c38860 (f : 𝓞 K →ₗ[𝓞 K] (Fin N → K)) (D : Ideal (𝓞 K)) :
    (Submodule.map f D).toAddSubgroup = D.toAddSubgroup.map f.toAddMonoidHom := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«map_toAddSubgroup'» := P2M_GroundTheory_Heights__Heights_NineStatements_map_toAddSubgroup__e3ac20c38860
