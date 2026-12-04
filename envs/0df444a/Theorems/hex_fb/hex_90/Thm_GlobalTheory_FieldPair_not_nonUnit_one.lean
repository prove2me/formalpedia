-- Prove2me | Theorems.hex_fb.hex_90.Thm_GlobalTheory_FieldPair_not_nonUnit_one
-- name    : GlobalTheory.FieldPair.not_nonUnit_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:37.5168+00:00
-- url     : https://prove2.me/theorems/fb906ee5-8863-5ce6-8603-5a48022ae2eb
-- title:
--   Field Pair: not non Unit one
-- statement:
--   The Field Pair construction uses the not non Unit one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L85-L88

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
set_option autoImplicit false
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.not_nonUnit_one (R : Subring K) : ¬ _root_.GlobalTheory.FieldPair.NonUnit R 1 := by sorry
