-- Prove2me | Theorems.hex_e4.hex_50.Thm_Formalism_L2_FormalSeriesBounds_cEqSelf_holds
-- name    : Formalism.L2.FormalSeriesBounds.cEqSelf_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T04:03:24.849211+00:00
-- url     : https://prove2.me/theorems/e45045e8-f503-5e6d-8cd7-575d2981ee55
-- title:
--   Formal Series Bounds: c Eq Self holds
-- statement:
--   The Formal Series Bounds construction uses the c Eq Self holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L124-L129

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open CEqGen

theorem Formalism.L2.FormalSeriesBounds.cEqSelf_holds : CEqSelfSt := by sorry
