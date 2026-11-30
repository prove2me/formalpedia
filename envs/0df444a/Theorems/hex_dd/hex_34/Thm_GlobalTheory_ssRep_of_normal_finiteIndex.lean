-- Prove2me | Theorems.hex_dd.hex_34.Thm_GlobalTheory_ssRep_of_normal_finiteIndex
-- name    : GlobalTheory.ssRep_of_normal_finiteIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:49:26.534333+00:00
-- url     : https://prove2.me/theorems/dd348c18-e987-404b-8599-eeddfddaedbd
-- title:
--   Global Theory: ss Rep of normal finite Index
-- statement:
--   The Global Theory construction uses the ss Rep of normal finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleOfRestrictNormalFiniteIndex.lean#L9-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleOfRestrictNormalFiniteIndex.lean#L9-L101

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleOfRestrictNormalFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory
open scoped BigOperators

theorem GlobalTheory.ssRep_of_normal_finiteIndex : ∀ (H k : Type) [Group H] [Field k] [CharZero k] (a : ℕ)
    (ρ : H →* GL (Fin a) k) (N : Subgroup H), N.Normal → N.FiniteIndex →
    IsSSRep (ρ.comp N.subtype) → IsSSRep ρ := by sorry
