-- Prove2me | Theorems.hex_de.hex_9b.Thm_GlobalTheory_NT_Model_nums_example
-- name    : GlobalTheory.NT.Model.nums_example
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:51.841886+00:00
-- url     : https://prove2.me/theorems/de9b88d9-0e38-59df-b423-d6c27ebc9c92
-- title:
--   Model: nums example
-- statement:
--   The Model construction uses the nums example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L403-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L403-L454

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NT GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT

theorem GlobalTheory.NT.Model.nums_example : QNum (Real.exp 1) 5 11 ∧ DNum (Real.exp 1) 5 11 7 := by sorry
