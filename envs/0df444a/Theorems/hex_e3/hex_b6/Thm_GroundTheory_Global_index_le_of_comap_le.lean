-- Prove2me | Theorems.hex_e3.hex_b6.Thm_GroundTheory_Global_index_le_of_comap_le
-- name    : GroundTheory.Global.index_le_of_comap_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:45:02.25047+00:00
-- url     : https://prove2.me/theorems/e3b6473d-047c-52ac-9d3e-a035c81d2de2
-- title:
--   Global: index le of comap le
-- statement:
--   The Global construction uses the index le of comap le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L22-L31

import Mathlib
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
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
open NumberField Module Polynomial IntermediateField
variable {G G' : Type*} [Group G] [Group G']

theorem GroundTheory.Global.index_le_of_comap_le (f : G →* G') {H : Subgroup G} {H' : Subgroup G'}
    (hle : H'.comap f ≤ H) (hH' : H'.index ≠ 0) : H.index ≠ 0 ∧ H.index ≤ H'.index := by sorry
