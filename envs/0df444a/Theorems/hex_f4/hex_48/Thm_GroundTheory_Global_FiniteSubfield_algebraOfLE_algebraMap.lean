-- Prove2me | Theorems.hex_f4.hex_48.Thm_GroundTheory_Global_FiniteSubfield_algebraOfLE_algebraMap
-- name    : GroundTheory.Global.FiniteSubfield.algebraOfLE_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:33:31.150511+00:00
-- url     : https://prove2.me/theorems/f448199a-3c0d-5f88-bc73-e343ce211a5e
-- title:
--   Finite Subfield: algebra Of LE algebra Map
-- statement:
--   The Finite Subfield construction uses the algebra Of LE algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L30-L32

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_a9.hex_3c.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassMapIdeleClassMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield

theorem GroundTheory.Global.FiniteSubfield.algebraOfLE_algebraMap {F E : FiniteSubfield} (h : F ≤ E) (x : F.1) :
    ((@algebraMap F.1 E.1 _ _ (algebraOfLE h) x : E.1) : ℚ̄) = x := by sorry
