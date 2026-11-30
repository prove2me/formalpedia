-- Prove2me | Theorems.hex_df.hex_e5.Thm_GroundTheory_FunctionField_WeilDifferential_exists_ne_zero
-- name    : GroundTheory.FunctionField.WeilDifferential.exists_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:13.445137+00:00
-- url     : https://prove2.me/theorems/dfe562fe-7d79-538b-b2ee-8b06abd96653
-- title:
--   Weil Differential: exists ne zero
-- statement:
--   The Weil Differential construction uses the exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/WeilDifferential.lean#L268-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/WeilDifferential.lean#L268-L278

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
open GroundTheory.FunctionField.WeilDifferential

theorem GroundTheory.FunctionField.WeilDifferential.exists_ne_zero : ∃ ω : WeilDifferential k K, ω ≠ 0 := by sorry
