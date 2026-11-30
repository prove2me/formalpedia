-- Prove2me | Theorems.hex_f1.hex_b1.Thm_Formalism_ExponentWindows_E_S1_back_spec
-- name    : Formalism.ExponentWindows.E.S1.back_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:30:51.986918+00:00
-- url     : https://prove2.me/theorems/f1b1bb0c-48ff-5936-9973-414d9729573e
-- title:
--   S1: back spec
-- statement:
--   The S1 construction uses the back spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L231-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L231-L231

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)

theorem Formalism.ExponentWindows.E.S1.back_spec (i : ZMod n) : i - (back Cu i : ZMod n) ∈ Cu.cuts := by sorry
