-- Prove2me | Theorems.hex_ee.hex_65.Thm_GlobalTheory_LKRes_locPart_of_normal
-- name    : GlobalTheory.LKRes.locPart_of_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:47:00.696517+00:00
-- url     : https://prove2.me/theorems/ee65e80c-1368-54b8-9493-649d2144d527
-- title:
--   LKRes: loc Part of normal
-- statement:
--   The LKRes construction uses the loc Part of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwOrbMEqTwOrbUOfNormal.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TwOrbMEqTwOrbUOfNormal.lean#L46-L55

import Mathlib
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKRes
variable {G : Type} [Group G]

theorem GlobalTheory.LKRes.locPart_of_normal (T K : Subgroup G) [hK : K.Normal] (x : G) : GlobalTheory.LKLoc.locPart T K x = T ⊓ K := by sorry
