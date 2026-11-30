-- Prove2me | Theorems.hex_e5.hex_50.Thm_Formalism_MainNotions_WachCoordinates_kdOf_thin
-- name    : Formalism.MainNotions.WachCoordinates.kdOf_thin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:02:35.975182+00:00
-- url     : https://prove2.me/theorems/e550c9de-5002-56ed-9bd7-076b575360bb
-- title:
--   Wach Coordinates: kd Of thin
-- statement:
--   The Wach Coordinates construction uses the kd Of thin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExponentWindowSubsetShort.lean#L18-L20

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)

theorem Formalism.MainNotions.WachCoordinates.kdOf_thin {n : ℕ} {ty : ZMod n → LT} {i : ZMod n} : kdOf ty i = Kind.thin ↔ ty i = LT.thin := by sorry
