-- Prove2me | Theorems.hex_e5.hex_bc.Thm_GroundTheory_FunctionField_Divisor_riemann_inequality
-- name    : GroundTheory.FunctionField.Divisor.riemann_inequality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:22:11.739038+00:00
-- url     : https://prove2.me/theorems/e5bce40f-b11a-5b42-b6b1-834b6ee13ae9
-- title:
--   Divisor: riemann inequality
-- statement:
--   The Divisor construction uses the riemann inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L160-L164

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.riemann_inequality (hk : algebraicClosure k K = ⊥) (D : Divisor k K) :
    deg D + 1 - (genus k K : ℤ) ≤ finrank k (L D) := by sorry
