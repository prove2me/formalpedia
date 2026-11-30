-- Prove2me | Theorems.hex_ee.hex_69.Thm_GlobalTheory_scale_one_lt_a
-- name    : GlobalTheory.scale_one_lt_a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:49:30.960183+00:00
-- url     : https://prove2.me/theorems/ee6931da-6510-5412-b4fa-fe32a41faeb0
-- title:
--   Global Theory: scale one lt a
-- statement:
--   The Global Theory construction uses the scale one lt a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleOneLtA.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ScaleOneLtA.lean#L10-L19

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_47.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleOneLtA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory

theorem GlobalTheory.scale_one_lt_a (s : Scale) : 1 < s.a := by sorry
