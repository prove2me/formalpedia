-- Prove2me | Theorems.hex_dd.hex_1d.Thm_GroundTheory_FunctionField_Place_exists_near_one
-- name    : GroundTheory.FunctionField.Place.exists_near_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:09:18.534623+00:00
-- url     : https://prove2.me/theorems/dd1d65fb-67ce-4c33-9818-a323232c6abc
-- title:
--   Place: exists near one
-- statement:
--   The Place construction uses the exists near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L99-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L99-L125

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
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
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.exists_near_one (v : Place k K) (S : Finset (Place k K)) (hv : v ∉ S) (n : ℤ) :
    ∃ e : K, v.valuation (e - 1) ≤ WithZero.exp (-n) ∧
      ∀ w ∈ S, w.valuation e ≤ WithZero.exp (-n) := by sorry
