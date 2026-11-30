-- Prove2me | Theorems.hex_e2.hex_79.Thm_GroundTheory_LocalField_FormalGroup_unitsReduce_unitsMk
-- name    : GroundTheory.LocalField.FormalGroup.unitsReduce_unitsMk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:15.916674+00:00
-- url     : https://prove2.me/theorems/e2797282-d7c4-575f-9dec-8a33c2394036
-- title:
--   Formal Group: units Reduce units Mk
-- statement:
--   The Formal Group construction uses the units Reduce units Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L120-L122

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K]

theorem GroundTheory.LocalField.FormalGroup.unitsReduce_unitsMk (π : 𝒪[K]) {m n : ℕ} (h : m ≤ n) (u : 𝒪[K]ˣ) :
    unitsReduce π h (unitsMk π n u) = unitsMk π m u := by sorry
