-- Prove2me | Theorems.hex_f0.hex_f5.Thm_GroundTheory_LocalField_valuativeExtension_trans
-- name    : GroundTheory.LocalField.valuativeExtension_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:05:05.030573+00:00
-- url     : https://prove2.me/theorems/f0f50e3a-c62e-468f-a6c6-0b87507901d4
-- title:
--   Local Field: valuative Extension trans
-- statement:
--   The Local Field construction uses the valuative Extension trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Integers.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/Integers.lean#L162-L166

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable (K L M : Type*) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Field M] [ValuativeRel M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

theorem GroundTheory.LocalField.valuativeExtension_trans [ValuativeExtension K L] [ValuativeExtension L M] :
    ValuativeExtension K M := by sorry
