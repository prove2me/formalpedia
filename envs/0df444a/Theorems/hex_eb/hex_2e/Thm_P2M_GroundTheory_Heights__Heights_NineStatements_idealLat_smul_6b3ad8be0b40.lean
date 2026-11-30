-- Prove2me | Theorems.hex_eb.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_smul_6b3ad8be0b40
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_smul_6b3ad8be0b40
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:13.128218+00:00
-- url     : https://prove2.me/theorems/eb2e232f-77b1-5622-843b-5c79b731558a
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements ideal Lat smul 6b3ad8be0b40: P2 M Ground Theory Heights  Heights Nine Statements ideal Lat smul 6b3ad8be0b40
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements ideal Lat smul 6b3ad8be0b40 construction uses the P2 M Ground Theory Heights  Heights Nine Statements ideal Lat smul 6b3ad8be0b40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/DiffLatFree.lean#L47-L60

import Mathlib
import Definitions.hex_21.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DifferentLatIndex
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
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
variable {F : Type} [Field F] [NumberField F] {N ρ : ℕ}
omit [NumberField F]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_smul_6b3ad8be0b40 (w : Fin ρ → Fin N → F) (r : 𝓞 F) (a : Ideal (𝓞 F)) :
    idealLat (fun i => r • w i) a = idealLat w (Ideal.span {r} * a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«idealLat_smul» := P2M_GroundTheory_Heights__Heights_NineStatements_idealLat_smul_6b3ad8be0b40
