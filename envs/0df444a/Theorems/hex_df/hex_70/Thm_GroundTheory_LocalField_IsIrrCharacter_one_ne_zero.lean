-- Prove2me | Theorems.hex_df.hex_70.Thm_GroundTheory_LocalField_IsIrrCharacter_one_ne_zero
-- name    : GroundTheory.LocalField.IsIrrCharacter.one_ne_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:33:01.397369+00:00
-- url     : https://prove2.me/theorems/df70a1df-fbe6-4b6f-8daa-8b0bbff29994
-- title:
--   Is Irr Character: one ne zero
-- statement:
--   The Is Irr Character construction uses the one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/BrauerInductionCharacters.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/BrauerInductionCharacters.lean#L177-L180

import Mathlib
import Definitions.hex_2a.hex_c3.Def_GroundTheory_LocalFields_BrauerInductionCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Module Representation
universe u
variable {G : Type*} [Group G] [Fintype G]
omit [Fintype G]

theorem GroundTheory.LocalField.IsIrrCharacter.one_ne_zero {χ : G → ℂ} (h : IsIrrCharacter χ) : χ 1 ≠ 0 := by sorry
