-- Prove2me | Theorems.hex_f2.hex_09.Thm_Formalism_MainNotions_UnusedSlot80_secCrit0L_of_pieces
-- name    : Formalism.MainNotions.UnusedSlot80.secCrit0L_of_pieces
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:33:03.86014+00:00
-- url     : https://prove2.me/theorems/f2097a9e-79a7-5a2b-a421-c070fa513713
-- title:
--   Unused Slot80: sec Crit0 L of pieces
-- statement:
--   The Unused Slot80 construction uses the sec Crit0 L of pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfLevelZeroParts.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfLevelZeroParts.lean#L76-L81

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.secCrit0L_of_pieces (D : D7) (HW : HWOf D.loc) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) :
    SecCrit0L D HW := by sorry
