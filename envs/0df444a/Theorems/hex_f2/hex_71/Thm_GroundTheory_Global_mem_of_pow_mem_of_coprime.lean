-- Prove2me | Theorems.hex_f2.hex_71.Thm_GroundTheory_Global_mem_of_pow_mem_of_coprime
-- name    : GroundTheory.Global.mem_of_pow_mem_of_coprime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:50:52.195011+00:00
-- url     : https://prove2.me/theorems/f2710338-d557-5f4d-9c01-9f26b428c052
-- title:
--   Global: mem of pow mem of coprime
-- statement:
--   The Global construction uses the mem of pow mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Statement.lean#L42-L49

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

theorem GroundTheory.Global.mem_of_pow_mem_of_coprime {H : Subgroup G} {x : G} {a b : ℕ} (hab : a.Coprime b)
    (ha : x ^ a ∈ H) (hb : x ^ b ∈ H) : x ∈ H := by sorry
